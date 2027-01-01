// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Contributors to the Eclipse uProtocol Project

//! Bounded subscriber holder tracking for one topic, generic over its capacity `H`.
//!
//! Every operation is a bounded loop over the `H` slots, so the behaviour (and its
//! proof) holds for every capacity.

use crate::expiry::{same_instant, ExpiryWindow};
use crate::relay::{RelayVersion, TopicPolicy, TopicRelation};

/// Persistent subscriber row indexed by canonical caller identity (spec `Holder`).
///
/// `uses_peer` and `remote_forwarding` cache `Policy.usesPeer` and
/// `Policy.remoteForwarding` of the caller; the caller keeps them consistent.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct SubscriberHolder {
    /// Stable numeric compatibility handle for sampling and display.
    pub client_id: u32,
    /// Canonical caller key identity.
    pub caller_key: u64,
    /// Whether this subscriber requires onward peer commands.
    pub uses_peer: bool,
    /// Whether this subscriber is served across a forwarding boundary.
    pub remote_forwarding: bool,
    /// Individual relationship status.
    pub status: TopicRelation,
    /// Independent lifetime and sampling interval preferences.
    pub window: ExpiryWindow,
    /// Last sampled publication timestamp in milliseconds, if any.
    pub last_sample_ms: Option<u64>,
}

impl PartialEq for SubscriberHolder {
    fn eq(&self, other: &Self) -> bool {
        (self.client_id == other.client_id)
            & (self.caller_key == other.caller_key)
            & (self.uses_peer == other.uses_peer)
            & (self.remote_forwarding == other.remote_forwarding)
            & (self.status == other.status)
            & (self.window == other.window)
            & same_instant(self.last_sample_ms, other.last_sample_ms)
    }
}

impl Eq for SubscriberHolder {}

impl SubscriberHolder {
    /// Decide whether a publication arriving at `now_ms` is sampled for this holder
    /// (the `due` predicate of spec `sample`).
    #[must_use]
    pub const fn is_sample_due(&self, version: RelayVersion, now_ms: u64) -> bool {
        let pacing = match self.last_sample_ms {
            None => true,
            Some(prev) => {
                let interval = match self.window.period_ms {
                    Some(v) => v,
                    None => 0,
                };
                matches!(prev.checked_add(interval as u64), Some(due) if due <= now_ms)
            }
        };
        matches!(self.status, TopicRelation::Active)
            & (!self.remote_forwarding | matches!(version, RelayVersion::V3) | pacing)
    }
}

/// The bounded table refused a new row because every slot holds another caller.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub struct TableFull;

#[cfg(not(charon))]
impl core::fmt::Display for TableFull {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("every slot of the holder table holds another caller")
    }
}

#[cfg(not(charon))]
impl core::error::Error for TableFull {}

type Slot = Option<SubscriberHolder>;

/// One storage cell of a [`HolderTable`]: a row, or nothing.
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
struct HolderSlot {
    holder: Slot,
}

/// An empty cell, the repeat operand of a fresh cell array.
const EMPTY_SLOT: HolderSlot = HolderSlot { holder: None };

/// Bounded table of at most `H` subscriber holders for one topic, in insertion order
/// (spec `State.holders`).
///
/// The deployment chooses `H`. Two tables are equal when they hold the same rows in the
/// same order; cells left empty by a removal are not compared. [`HolderTable::row`] indexes
/// cells, not rows: visit `0..H`, because a removal can leave a gap below
/// [`HolderTable::len`].
///
/// ```
/// use up_subscription_core::{ExpiryWindow, HolderTable, SubscriberHolder, TableFull, TopicRelation};
///
/// let caller = |caller_key| SubscriberHolder {
///     client_id: 7,
///     caller_key,
///     uses_peer: true,
///     remote_forwarding: false,
///     status: TopicRelation::Pending,
///     window: ExpiryWindow::unbounded(),
///     last_sample_ms: None,
/// };
/// let mut table = HolderTable::<1>::new();
/// table.upsert(caller(1))?;
/// // The only slot is taken. A new caller is refused and a renewal still fits.
/// assert_eq!(table.upsert(caller(2)), Err(TableFull));
/// table.upsert(SubscriberHolder { status: TopicRelation::Active, ..caller(1) })?;
/// assert_eq!(table.read_status(1), TopicRelation::Active);
/// // Removing the row frees the slot for the refused caller.
/// assert!(table.remove(1).is_some());
/// table.upsert(caller(2))?;
/// # Ok::<(), TableFull>(())
/// ```
///
/// The table is neither `Copy` nor `Clone`, so a stale table cannot be used after a
/// mutation, and its cells are private:
///
/// ```compile_fail,E0382
/// let table = up_subscription_core::HolderTable::<4>::new();
/// let first = table;
/// let second = table;
/// ```
///
/// ```compile_fail,E0599
/// let copy = up_subscription_core::HolderTable::<4>::new().clone();
/// ```
///
/// ```compile_fail,E0451
/// let forged = up_subscription_core::HolderTable::<0> { slots: [] };
/// ```
#[must_use]
#[cfg_attr(not(charon), derive(Debug))]
pub struct HolderTable<const H: usize> {
    slots: [HolderSlot; H],
}

/// Return the next occupied slot at or after `index` and the index immediately after it.
fn next_filled<const H: usize>(
    slots: &[HolderSlot; H],
    mut index: usize,
) -> (Option<SubscriberHolder>, usize) {
    let mut found: Option<SubscriberHolder> = None;
    while index < H && found.is_none() {
        found = slot_at(slots, index);
        index = index.saturating_add(1);
    }
    (found, index)
}

impl<const H: usize> PartialEq for HolderTable<H> {
    fn eq(&self, other: &Self) -> bool {
        let mut i: usize = 0;
        let mut j: usize = 0;
        let mut same = true;
        while same & ((i < H) | (j < H)) {
            let (left, next_i) = next_filled(&self.slots, i);
            let (right, next_j) = next_filled(&other.slots, j);
            i = next_i;
            j = next_j;
            same = match (left, right) {
                (Some(a), Some(b)) => a == b,
                (None, None) => true,
                _ => false,
            };
        }
        same
    }
}

impl<const H: usize> Eq for HolderTable<H> {}

impl<const H: usize> Default for HolderTable<H> {
    fn default() -> Self {
        HolderTable::new()
    }
}

/// The per-slot question asked by [`any_slot`].
#[derive(Copy, Clone)]
enum SlotTest {
    /// The row requires onward peer commands.
    Peer,
    /// The row is alive at the instant.
    Alive(u64),
    /// The row belongs to a caller other than the key.
    Other(u64),
    /// The row is peer-dependent and not covered by the shared window.
    Uncovered(ExpiryWindow),
}

/// The per-slot rewrite applied by [`edit_slots`].
#[derive(Copy, Clone)]
enum SlotEdit {
    /// Clear the row of the key.
    Drop(u64),
    /// Clear the row unless it is alive at the instant.
    KeepAlive(u64),
    /// Set the status of a peer-dependent row.
    SetPeer(TopicRelation),
}

fn is_peer(slot: Slot) -> bool {
    matches!(slot, Some(h) if h.uses_peer)
}

fn slot_covered(slot: Slot, shared: ExpiryWindow) -> bool {
    !matches!(slot, Some(h) if h.uses_peer && !shared.covers(h.window))
}

fn fold_peer(acc: Option<ExpiryWindow>, slot: Slot) -> Option<ExpiryWindow> {
    match (acc, slot) {
        (None, Some(h)) if h.uses_peer => Some(h.window),
        (Some(prev), Some(h)) if h.uses_peer => Some(prev.merge(h.window)),
        _ => acc,
    }
}

fn drop_key(slot: Slot, key: u64) -> Slot {
    match slot {
        Some(h) if h.caller_key != key => Some(h),
        _ => None,
    }
}

fn pick_key(acc: Slot, slot: Slot, key: u64) -> Slot {
    match (acc, slot) {
        (Some(h), _) => Some(h),
        (None, Some(h)) if h.caller_key == key => Some(h),
        _ => None,
    }
}

fn is_other(slot: Slot, key: u64) -> bool {
    matches!(slot, Some(h) if h.caller_key != key)
}

fn keep_alive(slot: Slot, now_ms: u64) -> Slot {
    match slot {
        Some(h) if h.window.is_alive(now_ms) => Some(h),
        _ => None,
    }
}

fn is_alive_slot(slot: Slot, now_ms: u64) -> bool {
    matches!(slot, Some(h) if h.window.is_alive(now_ms))
}

fn map_peer(slot: Slot, relation: TopicRelation) -> Slot {
    match slot {
        Some(h) if h.uses_peer => Some(SubscriberHolder {
            status: relation,
            ..h
        }),
        other => other,
    }
}

/// Whether a departing direct last holder has an unstopped live residual peer lease.
pub(crate) enum DirectRelease {
    /// No live residual peer lease, or a non-superseded stop is already open.
    NotNeeded,
    /// A residual peer lease is alive and no non-superseded stop is open.
    ResidualLease,
}

/// Whether any other subscriber row remains tracked besides the departing caller.
enum RemainingHolders {
    /// No other row remains in the table.
    Last,
    /// At least one other row remains tracked.
    HasOther,
}

fn is_slot_stop_due(
    slot: Slot,
    policy: TopicPolicy,
    remaining: RemainingHolders,
    direct: DirectRelease,
) -> bool {
    let last = matches!(remaining, RemainingHolders::Last);
    match slot {
        Some(h) => {
            if h.uses_peer {
                policy.remote
                    & match h.status {
                        TopicRelation::Active => last,
                        TopicRelation::Off => false,
                        TopicRelation::Pending => matches!(policy.version, RelayVersion::V3) | last,
                    }
            } else {
                matches!(policy.version, RelayVersion::V4)
                    & policy.remote
                    & last
                    & matches!(direct, DirectRelease::ResidualLease)
            }
        }
        None => false,
    }
}

// The four-way test is dispatched as a three-way step plus an out-of-line two-way step, so no
// target lowers it to a jump table (an indirect transfer the ELF stack audit cannot bound).
fn slot_hits(slot: Slot, test: SlotTest) -> bool {
    match test {
        SlotTest::Peer => is_peer(slot),
        SlotTest::Alive(now_ms) => is_alive_slot(slot, now_ms),
        keyed => slot_hits_keyed(slot, keyed),
    }
}

#[inline(never)]
fn slot_hits_keyed(slot: Slot, test: SlotTest) -> bool {
    if let SlotTest::Other(key) = test {
        is_other(slot, key)
    } else if let SlotTest::Uncovered(shared) = test {
        !slot_covered(slot, shared)
    } else {
        false
    }
}

fn edit_slot(slot: Slot, edit: SlotEdit) -> Slot {
    match edit {
        SlotEdit::Drop(key) => drop_key(slot, key),
        SlotEdit::KeepAlive(now_ms) => keep_alive(slot, now_ms),
        SlotEdit::SetPeer(relation) => map_peer(slot, relation),
    }
}

/// Slot `index`, or an empty slot past the end.
fn slot_at<const H: usize>(slots: &[HolderSlot; H], index: usize) -> Slot {
    match slots.get(index) {
        Some(cell) => cell.holder,
        None => None,
    }
}

/// Replace slot `index`; an index past the end leaves the slots unchanged.
fn put_slot<const H: usize>(slots: &mut [HolderSlot; H], index: usize, slot: Slot) {
    if let Some(cell) = slots.get_mut(index) {
        cell.holder = slot;
    }
}

/// Whether any slot passes `test`.
fn any_slot<const H: usize>(slots: &[HolderSlot; H], test: SlotTest) -> bool {
    let mut hit = false;
    let mut index: usize = 0;
    while index < H {
        hit |= slot_hits(slot_at(slots, index), test);
        index = index.saturating_add(1);
    }
    hit
}

/// Rewrite every slot with `edit`, in place.
fn edit_slots<const H: usize>(slots: &mut [HolderSlot; H], edit: SlotEdit) {
    let mut index: usize = 0;
    while index < H {
        let slot = edit_slot(slot_at(slots, index), edit);
        put_slot(slots, index, slot);
        index = index.saturating_add(1);
    }
}

impl<const H: usize> HolderTable<H> {
    /// Construct an empty table (spec `[]`).
    pub const fn new() -> Self {
        HolderTable {
            slots: [EMPTY_SLOT; H],
        }
    }

    fn find(&self, key: u64) -> Slot {
        let mut found: Slot = None;
        let mut index: usize = 0;
        while index < H {
            found = pick_key(found, slot_at(&self.slots, index), key);
            index = index.saturating_add(1);
        }
        found
    }

    /// Count the tracked rows (spec `List.length`).
    #[must_use]
    pub fn len(&self) -> usize {
        let mut count: usize = 0;
        let mut index: usize = 0;
        while index < H {
            if slot_at(&self.slots, index).is_some() {
                count = count.saturating_add(1);
            }
            index = index.saturating_add(1);
        }
        count
    }

    /// Report whether no row is tracked (spec `List.isEmpty`).
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Read the status of `caller_key`, defaulting to `Off` (spec `State.readUri`).
    pub fn read_status(&self, caller_key: u64) -> TopicRelation {
        match self.find(caller_key) {
            Some(holder) => holder.status,
            None => TopicRelation::Off,
        }
    }

    /// Report whether any row requires onward peer commands (spec `State.demand` nonempty).
    #[must_use]
    pub fn has_peer_demand(&self) -> bool {
        any_slot(&self.slots, SlotTest::Peer)
    }

    /// Report whether any row is still alive at `now_ms`.
    #[must_use]
    pub fn has_alive_holder(&self, now_ms: u64) -> bool {
        any_slot(&self.slots, SlotTest::Alive(now_ms))
    }

    /// Combine every peer-dependent demand (spec `aggregate` over `State.demand`).
    pub fn aggregate_peer_demand(&self, policy: TopicPolicy) -> ExpiryWindow {
        let mut merged: Option<ExpiryWindow> = None;
        let mut index: usize = 0;
        while index < H {
            merged = fold_peer(merged, slot_at(&self.slots, index));
            index = index.saturating_add(1);
        }
        match merged {
            Some(w) if policy.indefinite => ExpiryWindow {
                expiry_ms: None,
                ..w
            },
            Some(w) => w,
            None => ExpiryWindow::unbounded(),
        }
    }

    /// Report whether `shared` is alive at `now_ms` and covers every peer-dependent row
    /// (the `enough` predicate of spec `needsStart`).
    #[must_use]
    pub fn covers_peer_demand(&self, now_ms: u64, shared: ExpiryWindow) -> bool {
        shared.is_alive(now_ms) & !any_slot(&self.slots, SlotTest::Uncovered(shared))
    }

    /// Decide whether the departure of `caller_key` owes a remote stop (the full `due`
    /// decision of spec `leaveKey`, preserving the peer branch and releasing any live
    /// residual peer lease when a v4 direct last holder departs without an open stop).
    #[must_use]
    pub(crate) fn is_leave_stop_due(
        &self,
        policy: TopicPolicy,
        caller_key: u64,
        direct: DirectRelease,
    ) -> bool {
        let remaining = if any_slot(&self.slots, SlotTest::Other(caller_key)) {
            RemainingHolders::HasOther
        } else {
            RemainingHolders::Last
        };
        is_slot_stop_due(self.find(caller_key), policy, remaining, direct)
    }

    /// Put `incoming` first, followed by every other caller's row in order (the join
    /// rows of spec `acceptJoin`). Refuses, unchanged, when `H` other callers are
    /// already tracked.
    ///
    /// # Errors
    ///
    /// [`TableFull`] when the other callers' rows leave no slot for `incoming`.
    pub fn upsert(&mut self, incoming: SubscriberHolder) -> Result<(), TableFull> {
        let key = incoming.caller_key;
        let mut rows: [HolderSlot; H] = [EMPTY_SLOT; H];
        put_slot(&mut rows, 0, Some(incoming));
        let mut full = H == 0;
        let mut next: usize = 1;
        let mut index: usize = 0;
        while index < H {
            let kept = drop_key(slot_at(&self.slots, index), key);
            if kept.is_some() {
                if next < H {
                    put_slot(&mut rows, next, kept);
                    next = next.saturating_add(1);
                } else {
                    full = true;
                }
            }
            index = index.saturating_add(1);
        }
        if full {
            return Err(TableFull);
        }
        self.slots = rows;
        Ok(())
    }

    /// Remove every row of `caller_key` and return it (spec `leaveKey` rows and member).
    pub fn remove(&mut self, caller_key: u64) -> Option<SubscriberHolder> {
        let found = self.find(caller_key);
        edit_slots(&mut self.slots, SlotEdit::Drop(caller_key));
        found
    }

    /// Retain only rows alive at `now_ms` (spec `ageAll` surviving rows).
    pub fn expire(&mut self, now_ms: u64) {
        edit_slots(&mut self.slots, SlotEdit::KeepAlive(now_ms));
    }

    /// Set the status of every peer-dependent row (spec `setAll`).
    pub fn set_peer_status(&mut self, relation: TopicRelation) {
        edit_slots(&mut self.slots, SlotEdit::SetPeer(relation));
    }

    /// Return the slot `index` (`0..H`) in table order, if it holds a row.
    #[must_use]
    pub fn row(&self, index: usize) -> Option<SubscriberHolder> {
        slot_at(&self.slots, index)
    }
}
