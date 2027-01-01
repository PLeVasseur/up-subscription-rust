// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Contributors to the Eclipse uProtocol Project

//! Remote command attempts and versioned subscription state transitions.
//!
//! An attempt's identity, kind, deadlines and options are fixed at allocation and only
//! its phase moves; the state's Subscribe and Unsubscribe slots accept only matching
//! kinds.

use crate::expiry::{same_instant, ExpiryWindow, StopDebt};
use crate::holders::{DirectRelease, HolderTable};
use crate::relay::{RelayKind, RelayVersion, TopicPolicy, TopicRelation};

/// Caller type code of the authenticated service owner allowed to reset (spec `.reset 0`).
pub const SERVICE_CALLER_TYPE: u16 = 0;

/// Retry lifecycle of one attempt (spec `Phase`).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum AttemptPhase {
    /// The RPC can still accept a response.
    Live,
    /// The service timer fired; the RPC may still settle.
    TimedOut,
    /// Queued to recheck need before dispatch.
    Queued,
    /// Accepts confirmation or repair evidence only; never decides status or retries.
    Superseded,
}

/// Service retry and RPC deadline durations (spec `Policy.timeout`, `Policy.rpcDeadline`).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct AttemptTiming {
    /// Service retry decision delay in milliseconds.
    pub timeout_ms: u64,
    /// RPC request deadline duration in milliseconds.
    pub rpc_deadline_ms: u64,
}

/// One logical remote command and its current wire attempt (spec `Call`).
///
/// An attempt is neither `Copy` nor `Clone`, so one command has one owner. Its fields are
/// private and change only through the transitions below:
///
/// ```compile_fail,E0382
/// use up_subscription_core::RemoteAttempt;
/// fn twice(attempt: RemoteAttempt) -> (RemoteAttempt, RemoteAttempt) {
///     (attempt, attempt)
/// }
/// ```
///
/// ```compile_fail,E0451
/// use up_subscription_core::{AttemptPhase, ExpiryWindow, RelayKind, RemoteAttempt};
/// let forged = RemoteAttempt {
///     wire_id: 0, generation: 0, command: RelayKind::Subscribe, retry_due_ms: 0,
///     options: ExpiryWindow::unbounded(), lifecycle: AttemptPhase::Live,
///     transport_sequence: 0, request_deadline_ms: u64::MAX,
/// };
/// ```
///
/// ```compile_fail,E0616
/// use up_subscription_core::RemoteAttempt;
/// fn extend(attempt: &mut RemoteAttempt) { attempt.request_deadline_ms = u64::MAX; }
/// ```
#[must_use]
#[derive(PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct RemoteAttempt {
    wire_id: u64,
    generation: u64,
    command: RelayKind,
    retry_due_ms: u64,
    options: ExpiryWindow,
    lifecycle: AttemptPhase,
    transport_sequence: u64,
    request_deadline_ms: u64,
}

impl RemoteAttempt {
    /// Fresh transmission identifier allocated per send.
    #[must_use]
    pub const fn attempt_id(&self) -> u64 {
        self.wire_id
    }

    /// Membership generation when issued.
    #[must_use]
    pub const fn episode(&self) -> u64 {
        self.generation
    }

    /// Subscribe or Unsubscribe.
    pub const fn kind(&self) -> RelayKind {
        self.command
    }

    /// Service retry decision time in milliseconds.
    #[must_use]
    pub const fn due_ms(&self) -> u64 {
        self.retry_due_ms
    }

    /// Lifetime and sampling options sent on this command.
    pub const fn window(&self) -> ExpiryWindow {
        self.options
    }

    /// Current lifecycle phase.
    pub const fn phase(&self) -> AttemptPhase {
        self.lifecycle
    }

    /// Transport-level causal sequence number spanning resets.
    #[must_use]
    pub const fn sequence(&self) -> u64 {
        self.transport_sequence
    }

    /// Immutable inclusive RPC request deadline in milliseconds.
    #[must_use]
    pub const fn rpc_due_ms(&self) -> u64 {
        self.request_deadline_ms
    }

    /// Apply a service timer for `target_id` observed at `now_ms` (spec `timeout`).
    pub fn time_out(&mut self, version: RelayVersion, now_ms: u64, target_id: u64) {
        let eligible = (self.wire_id == target_id) & matches!(self.lifecycle, AttemptPhase::Live);
        let reached = match version {
            RelayVersion::V4 => eligible & (self.retry_due_ms <= now_ms),
            RelayVersion::V3 => eligible & (self.retry_due_ms < now_ms),
        };
        if reached {
            self.lifecycle = AttemptPhase::TimedOut;
        }
    }

    /// Queue a timed-out attempt `target_id` for a retry decision (spec `step .queue`).
    pub fn queue(&mut self, target_id: u64) {
        if (self.wire_id == target_id) & matches!(self.lifecycle, AttemptPhase::TimedOut) {
            self.lifecycle = AttemptPhase::Queued;
        }
    }

    /// End retry eligibility of a live stop without fabricating a confirmation
    /// (spec `supersede`). Every other attempt is left unchanged.
    pub fn supersede(&mut self) {
        let live_stop = matches!(self.command, RelayKind::Unsubscribe)
            & matches!(self.lifecycle, AttemptPhase::Live);
        if live_stop {
            self.lifecycle = AttemptPhase::Superseded;
        }
    }

    const fn has_ended(&self, now_ms: u64) -> bool {
        matches!(self.lifecycle, AttemptPhase::Superseded) & (now_ms > self.retry_due_ms)
    }
}

/// The open fields of a [`SubscriptionState`], checked by [`SubscriptionState::from_parts`].
///
/// Both attempts must belong to this episode and occupy the slot of their kind.
/// A tracked Subscribe requires at least one holder with peer demand. Attempt IDs
/// must be distinct and below `next_attempt_id`. Transport sequences must be
/// distinct and below `sequence`. A recorded `peer_sequence` must also be below
/// `sequence`. The owner advances both counters before installing a plan.
#[must_use]
#[cfg_attr(not(charon), derive(Debug))]
pub struct StateParts<const H: usize> {
    /// Monotonic clock reading in milliseconds.
    pub now_ms: u64,
    /// Bounded durable subscriber table.
    pub holders: HolderTable<H>,
    /// Local belief about the remote topic subscription status.
    pub remote_status: TopicRelation,
    /// Last positively confirmed upstream grant not cleared by a stop or refusal.
    pub established: Option<ExpiryWindow>,
    /// Last requested upstream coverage.
    pub promised: ExpiryWindow,
    /// Active membership generation.
    pub episode: u64,
    /// Next fresh wire transmission identifier.
    pub next_attempt_id: u64,
    /// The Subscribe call, if one is tracked; must have kind `Subscribe`.
    pub current_start: Option<RemoteAttempt>,
    /// The Unsubscribe call, if one is tracked; must have kind `Unsubscribe`.
    pub active_stop: Option<RemoteAttempt>,
    /// Logical stop obligations of this generation.
    pub stop_debt: StopDebt,
    /// Next monotonic logical stop command identifier spanning resets.
    pub next_stop_cmd: u64,
    /// An RPC failure permits the optional v4 recovery resend.
    pub failed: bool,
    /// The latest Subscribe success reported pending.
    pub remote_pending: bool,
    /// Monotonic transport-level command sequence number spanning resets.
    pub sequence: u64,
    /// Latest command sequence applied by an ordered peer, spanning resets.
    pub peer_sequence: Option<u64>,
}

fn same_window(first: Option<ExpiryWindow>, second: Option<ExpiryWindow>) -> bool {
    match (first, second) {
        (Some(a), Some(b)) => a == b,
        (None, None) => true,
        _ => false,
    }
}

fn same_attempt(first: &Option<RemoteAttempt>, second: &Option<RemoteAttempt>) -> bool {
    match (first, second) {
        (Some(a), Some(b)) => a == b,
        (None, None) => true,
        _ => false,
    }
}

impl<const H: usize> PartialEq for StateParts<H> {
    fn eq(&self, other: &Self) -> bool {
        (self.now_ms == other.now_ms)
            & (self.holders == other.holders)
            & (self.remote_status == other.remote_status)
            & same_window(self.established, other.established)
            & (self.promised == other.promised)
            & (self.episode == other.episode)
            & (self.next_attempt_id == other.next_attempt_id)
            & same_attempt(&self.current_start, &other.current_start)
            & same_attempt(&self.active_stop, &other.active_stop)
            & (self.stop_debt == other.stop_debt)
            & (self.next_stop_cmd == other.next_stop_cmd)
            & (self.failed == other.failed)
            & (self.remote_pending == other.remote_pending)
            & (self.sequence == other.sequence)
            & same_instant(self.peer_sequence, other.peer_sequence)
    }
}

impl<const H: usize> Eq for StateParts<H> {}

/// Why [`SubscriptionState::validate_parts`] and [`SubscriptionState::from_parts`]
/// refused a [`StateParts`]. The first broken invariant is reported, in the order listed
/// here.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum StateRefusal {
    /// The Subscribe slot held an Unsubscribe attempt.
    StartSlotKind,
    /// The Unsubscribe slot held a Subscribe attempt.
    StopSlotKind,
    /// The Subscribe slot's episode does not match [`StateParts::episode`].
    StartSlotEpisode,
    /// The Unsubscribe slot's episode does not match [`StateParts::episode`].
    StopSlotEpisode,
    /// A Subscribe attempt is tracked while no holder in [`StateParts::holders`] has peer
    /// demand.
    StartWithoutPeerDemand,
    /// The Subscribe slot's attempt identifier is not below [`StateParts::next_attempt_id`].
    StartSlotAttemptId,
    /// The Unsubscribe slot's attempt identifier is not below [`StateParts::next_attempt_id`].
    StopSlotAttemptId,
    /// Both slots carry the same attempt identifier.
    DuplicateAttemptId,
    /// The Subscribe slot's transport sequence is not below [`StateParts::sequence`].
    StartSlotSequence,
    /// The Unsubscribe slot's transport sequence is not below [`StateParts::sequence`].
    StopSlotSequence,
    /// Both slots carry the same transport sequence.
    DuplicateSequence,
    /// [`StateParts::peer_sequence`] is not below [`StateParts::sequence`].
    PeerSequenceAhead,
}

#[cfg(not(charon))]
impl core::fmt::Display for StateRefusal {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::StartSlotKind => "Subscribe slot holds an Unsubscribe attempt",
            Self::StopSlotKind => "Unsubscribe slot holds a Subscribe attempt",
            Self::StartSlotEpisode => "Subscribe slot episode does not match state episode",
            Self::StopSlotEpisode => "Unsubscribe slot episode does not match state episode",
            Self::StartWithoutPeerDemand => "Subscribe slot is populated with no peer demand",
            Self::StartSlotAttemptId => {
                "Subscribe slot attempt identifier is not below next_attempt_id"
            }
            Self::StopSlotAttemptId => {
                "Unsubscribe slot attempt identifier is not below next_attempt_id"
            }
            Self::DuplicateAttemptId => {
                "Subscribe and Unsubscribe slots share an attempt identifier"
            }
            Self::StartSlotSequence => "Subscribe slot transport sequence is not below sequence",
            Self::StopSlotSequence => "Unsubscribe slot transport sequence is not below sequence",
            Self::DuplicateSequence => "Subscribe and Unsubscribe slots share a transport sequence",
            Self::PeerSequenceAhead => "peer_sequence is not below sequence",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for StateRefusal {}

/// A refused [`SubscriptionState::from_parts`]: the reason, and the parts handed back.
///
/// [`StateParts`] owns the holder table and the attempts, which cannot be cloned, so a
/// refusal returns them unchanged for the caller to repair and retry. There is no `From`
/// conversion to [`StateRefusal`], because it would drop those rows silently. A caller
/// that has no use for the parts says so with `map_err(|error| error.refusal)`.
#[must_use]
#[derive(PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct StatePartsError<const H: usize> {
    /// Why the parts were refused.
    pub refusal: StateRefusal,
    /// The parts exactly as they were passed in.
    pub parts: StateParts<H>,
}

#[cfg(not(charon))]
impl<const H: usize> core::fmt::Display for StatePartsError<H> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.refusal, f)
    }
}

#[cfg(not(charon))]
impl<const H: usize> core::error::Error for StatePartsError<H> {
    #[inline]
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(&self.refusal)
    }
}

/// Authority of a reset request, decoded from the wire caller type.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum ResetCaller {
    /// The authenticated service owner ([`SERVICE_CALLER_TYPE`]).
    Service,
    /// Any other caller type.
    Other,
}

impl ResetCaller {
    /// Classify a wire caller type code.
    pub const fn from_caller_type(caller_type: u16) -> Self {
        if caller_type == SERVICE_CALLER_TYPE {
            ResetCaller::Service
        } else {
            ResetCaller::Other
        }
    }
}

/// Why [`SubscriptionState::reset`] left the state unchanged.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum ResetError {
    /// The caller may not reset (spec `.error .permissionDenied`).
    PermissionDenied,
    /// The 64-bit episode counter is exhausted (bounded-arithmetic refusal).
    EpisodeExhausted,
}

#[cfg(not(charon))]
impl core::fmt::Display for ResetError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::PermissionDenied => "caller may not reset the subscription state",
            Self::EpisodeExhausted => "membership episode counter is exhausted",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for ResetError {}

/// Per-topic subscription state across at most `H` holders, remote attempts, and resets
/// (spec `State`).
///
/// The state is neither `Copy` nor `Clone`, and its fields are read-only from outside:
///
/// ```compile_fail,E0382
/// let state = up_subscription_core::SubscriptionState::<4>::new(0);
/// let first = state;
/// let second = state;
/// ```
///
/// ```compile_fail,E0616
/// use up_subscription_core::SubscriptionState;
/// fn peek(state: &SubscriptionState<4>) -> bool { state.parts.current_start.is_some() }
/// ```
#[must_use]
#[derive(PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct SubscriptionState<const H: usize> {
    parts: StateParts<H>,
}

fn age_slot(slot: Option<RemoteAttempt>, now_ms: u64) -> (Option<RemoteAttempt>, bool) {
    match slot {
        Some(a) if a.has_ended(now_ms) => (None, true),
        other => (other, false),
    }
}

fn time_out_slot(
    slot: Option<RemoteAttempt>,
    version: RelayVersion,
    now_ms: u64,
    id: u64,
) -> Option<RemoteAttempt> {
    match slot {
        Some(mut a) => {
            a.time_out(version, now_ms, id);
            Some(a)
        }
        None => None,
    }
}

fn queue_slot(slot: Option<RemoteAttempt>, id: u64) -> Option<RemoteAttempt> {
    match slot {
        Some(mut a) => {
            a.queue(id);
            Some(a)
        }
        None => None,
    }
}

impl<const H: usize> SubscriptionState<H> {
    /// The empty state at `now_ms` (spec `{ now := now_ms }`).
    pub const fn new(now_ms: u64) -> Self {
        SubscriptionState {
            parts: StateParts {
                now_ms,
                holders: HolderTable::new(),
                remote_status: TopicRelation::Off,
                established: None,
                promised: ExpiryWindow::unbounded(),
                episode: 0,
                next_attempt_id: 0,
                current_start: None,
                active_stop: None,
                stop_debt: StopDebt::cleared(),
                next_stop_cmd: 0,
                failed: false,
                remote_pending: false,
                sequence: 0,
                peer_sequence: None,
            },
        }
    }

    /// Check, without taking ownership, that `parts` satisfies every slot, generation,
    /// peer-demand, and counter invariant required by [`SubscriptionState::from_parts`].
    ///
    /// # Errors
    ///
    /// [`StateRefusal`] names the first broken invariant in its variant order.
    pub fn validate_parts(parts: &StateParts<H>) -> Result<(), StateRefusal> {
        let start_slot = &parts.current_start;
        let stop_slot = &parts.active_stop;
        if matches!(start_slot, Some(a) if matches!(a.command, RelayKind::Unsubscribe)) {
            return Err(StateRefusal::StartSlotKind);
        }
        if matches!(stop_slot, Some(a) if matches!(a.command, RelayKind::Subscribe)) {
            return Err(StateRefusal::StopSlotKind);
        }
        if matches!(start_slot, Some(a) if a.generation != parts.episode) {
            return Err(StateRefusal::StartSlotEpisode);
        }
        if matches!(stop_slot, Some(a) if a.generation != parts.episode) {
            return Err(StateRefusal::StopSlotEpisode);
        }
        if start_slot.is_some() && !parts.holders.has_peer_demand() {
            return Err(StateRefusal::StartWithoutPeerDemand);
        }
        if matches!(start_slot, Some(a) if a.wire_id >= parts.next_attempt_id) {
            return Err(StateRefusal::StartSlotAttemptId);
        }
        if matches!(stop_slot, Some(a) if a.wire_id >= parts.next_attempt_id) {
            return Err(StateRefusal::StopSlotAttemptId);
        }
        if let Some(start) = start_slot {
            if matches!(stop_slot, Some(stop) if start.wire_id == stop.wire_id) {
                return Err(StateRefusal::DuplicateAttemptId);
            }
        }
        if matches!(start_slot, Some(a) if a.transport_sequence >= parts.sequence) {
            return Err(StateRefusal::StartSlotSequence);
        }
        if matches!(stop_slot, Some(a) if a.transport_sequence >= parts.sequence) {
            return Err(StateRefusal::StopSlotSequence);
        }
        if let Some(start) = start_slot {
            if matches!(
                stop_slot,
                Some(stop) if start.transport_sequence == stop.transport_sequence
            ) {
                return Err(StateRefusal::DuplicateSequence);
            }
        }
        if matches!(parts.peer_sequence, Some(ps) if ps >= parts.sequence) {
            return Err(StateRefusal::PeerSequenceAhead);
        }
        Ok(())
    }

    /// Assemble a state from parts that pass [`SubscriptionState::validate_parts`].
    ///
    /// # Errors
    ///
    /// [`StatePartsError`] carries the [`StateRefusal`] and the unchanged parts.
    #[expect(
        clippy::result_large_err,
        reason = "a refusal must return the move-only parts, and `Ok` holds the same bytes"
    )]
    pub fn from_parts(parts: StateParts<H>) -> Result<Self, StatePartsError<H>> {
        match Self::validate_parts(&parts) {
            Ok(()) => Ok(SubscriptionState { parts }),
            Err(refusal) => Err(StatePartsError { refusal, parts }),
        }
    }

    /// Release the open fields.
    pub fn into_parts(self) -> StateParts<H> {
        self.parts
    }

    /// Monotonic clock reading in milliseconds.
    #[must_use]
    pub const fn now_ms(&self) -> u64 {
        self.parts.now_ms
    }

    /// The bounded subscriber table.
    #[must_use = "reading the table does not change it"]
    pub const fn holders(&self) -> &HolderTable<H> {
        &self.parts.holders
    }

    /// Local belief about the remote topic subscription status.
    pub const fn remote_status(&self) -> TopicRelation {
        self.parts.remote_status
    }

    /// Last positively confirmed upstream grant.
    #[must_use]
    pub const fn established(&self) -> Option<ExpiryWindow> {
        self.parts.established
    }

    /// Last requested upstream coverage.
    pub const fn promised(&self) -> ExpiryWindow {
        self.parts.promised
    }

    /// Active membership generation.
    #[must_use]
    pub const fn episode(&self) -> u64 {
        self.parts.episode
    }

    /// Next fresh wire transmission identifier.
    #[must_use]
    pub const fn next_attempt_id(&self) -> u64 {
        self.parts.next_attempt_id
    }

    /// The tracked Subscribe call, whatever its phase.
    #[must_use]
    pub const fn current_start(&self) -> Option<&RemoteAttempt> {
        match &self.parts.current_start {
            Some(a) => Some(a),
            None => None,
        }
    }

    /// The tracked Unsubscribe call, whatever its phase.
    #[must_use]
    pub const fn active_stop(&self) -> Option<&RemoteAttempt> {
        match &self.parts.active_stop {
            Some(a) => Some(a),
            None => None,
        }
    }

    /// Logical stop obligations of this generation.
    pub const fn stop_debt(&self) -> StopDebt {
        self.parts.stop_debt
    }

    /// Next monotonic logical stop command identifier.
    #[must_use]
    pub const fn next_stop_cmd(&self) -> u64 {
        self.parts.next_stop_cmd
    }

    /// Whether an RPC failure permits the optional v4 recovery resend.
    #[must_use]
    pub const fn failed(&self) -> bool {
        self.parts.failed
    }

    /// Whether the latest Subscribe success reported pending.
    #[must_use]
    pub const fn remote_pending(&self) -> bool {
        self.parts.remote_pending
    }

    /// Monotonic transport-level command sequence number.
    #[must_use]
    pub const fn sequence(&self) -> u64 {
        self.parts.sequence
    }

    /// Latest command sequence applied by an ordered peer.
    #[must_use]
    pub const fn peer_sequence(&self) -> Option<u64> {
        self.parts.peer_sequence
    }

    fn is_live_start(&self, a: &RemoteAttempt) -> bool {
        let now = self.parts.now_ms;
        matches!(a.command, RelayKind::Subscribe)
            & matches!(a.lifecycle, AttemptPhase::Live)
            & (now <= a.retry_due_ms)
            & (now <= a.request_deadline_ms)
            & (a.generation == self.parts.episode)
    }

    fn live_start_window(&self) -> Option<ExpiryWindow> {
        match &self.parts.current_start {
            Some(a) => {
                if self.is_live_start(a) {
                    Some(a.options)
                } else {
                    None
                }
            }
            None => None,
        }
    }

    /// The Subscribe call that can still decide status (spec `currentStart`).
    #[must_use]
    pub fn live_start(&self) -> Option<&RemoteAttempt> {
        match &self.parts.current_start {
            Some(a) if self.is_live_start(a) => Some(a),
            _ => None,
        }
    }

    /// Report whether any logical stop awaits confirmation (spec `State.debt`).
    #[must_use]
    pub fn has_stop_debt(&self) -> bool {
        let d = self.parts.stop_debt;
        d.unresolved | (d.pending_stop_count > 0) | self.parts.active_stop.is_some()
    }

    /// Decide whether the peer rows of `incoming` need a new remote Subscribe
    /// (spec `needsStart`).
    #[must_use]
    pub fn needs_remote_start(&self, policy: TopicPolicy, incoming: &HolderTable<H>) -> bool {
        let t = self.parts.now_ms;
        let covered = match self.live_start_window() {
            Some(w) => incoming.covers_peer_demand(t, w),
            None => matches!(self.parts.established, Some(g) if incoming.covers_peer_demand(t, g)),
        };
        policy.remote & incoming.has_peer_demand() & (self.has_stop_debt() | !covered)
    }

    /// Report whether `attempt` is still required at its retry point (spec `required`).
    #[must_use]
    pub fn is_attempt_required(&self, attempt: &RemoteAttempt) -> bool {
        let unsettled = !matches!(attempt.lifecycle, AttemptPhase::Superseded);
        match attempt.command {
            RelayKind::Unsubscribe => unsettled,
            RelayKind::Subscribe => {
                unsettled
                    & (attempt.generation == self.parts.episode)
                    & self.parts.holders.has_peer_demand()
            }
        }
    }

    /// Plan the next attempt (spec `newCall`); `None` if a deadline exceeds the 64-bit clock.
    ///
    /// This is a pure preview. It reads [`SubscriptionState::next_attempt_id`] and
    /// [`SubscriptionState::sequence`] and advances neither, so planning twice yields two
    /// attempts with the same identifier. The owner makes the plan real by storing it and
    /// advancing both counters before the attempt is sent:
    ///
    /// ```
    /// use up_subscription_core::{
    ///     AttemptTiming, ExpiryWindow, RelayKind, SubscriberHolder, SubscriptionState,
    ///     TopicRelation,
    /// };
    ///
    /// let state = SubscriptionState::<4>::new(100);
    /// let timing = AttemptTiming { timeout_ms: 300, rpc_deadline_ms: 500 };
    /// let plan = || state.plan_attempt(RelayKind::Subscribe, timing, ExpiryWindow::unbounded());
    /// assert_eq!(plan(), plan());
    ///
    /// if let Some(attempt) = plan() {
    ///     let mut parts = state.into_parts();
    ///     parts.holders.upsert(SubscriberHolder {
    ///         client_id: 7, caller_key: 1, uses_peer: true, remote_forwarding: false,
    ///         status: TopicRelation::Pending, window: ExpiryWindow::unbounded(),
    ///         last_sample_ms: None,
    ///     })?;
    ///     parts.current_start = Some(attempt);
    ///     parts.next_attempt_id += 1;
    ///     parts.sequence += 1;
    ///     let state = SubscriptionState::from_parts(parts)?;
    ///     assert_eq!(state.live_start().map(|a| a.attempt_id()), Some(0));
    ///     assert_eq!(state.next_attempt_id(), 1);
    /// }
    /// # Ok::<(), Box<dyn core::error::Error>>(())
    /// ```
    #[must_use]
    pub fn plan_attempt(
        &self,
        kind: RelayKind,
        timing: AttemptTiming,
        window: ExpiryWindow,
    ) -> Option<RemoteAttempt> {
        let t = self.parts.now_ms;
        let (Some(retry_due_ms), Some(request_deadline_ms)) = (
            t.checked_add(timing.timeout_ms),
            t.checked_add(timing.rpc_deadline_ms),
        ) else {
            return None;
        };
        Some(RemoteAttempt {
            wire_id: self.parts.next_attempt_id,
            generation: self.parts.episode,
            command: kind,
            retry_due_ms,
            options: window,
            lifecycle: AttemptPhase::Live,
            transport_sequence: self.parts.sequence,
            request_deadline_ms,
        })
    }

    /// Decide whether the departure of `caller_key` owes a remote Unsubscribe (the full
    /// `due` decision of spec `leaveKey`); `lease_alive` reports whether any residual
    /// upstream peer lease is alive at [`SubscriptionState::now_ms`].
    ///
    /// A peer-dependent member follows spec `stopDue` unchanged (independent of
    /// `lease_alive` and `active_stop`). When a v4 direct last holder departs on a remote
    /// topic, a stop is owed iff a residual peer lease is alive and no non-superseded
    /// Unsubscribe is already open.
    ///
    /// Ask before removing the holder from the table, just as with
    /// [`SubscriptionState::is_expiry_stop_due`]:
    ///
    /// ```
    /// use up_subscription_core::{
    ///     ExpiryWindow, RelayVersion, SubscriberHolder, SubscriptionState, TopicPolicy,
    ///     TopicRelation,
    /// };
    /// # fn main() -> Result<(), Box<dyn core::error::Error>> {
    /// let policy = TopicPolicy { version: RelayVersion::V4, remote: true, indefinite: true };
    /// let mut parts = SubscriptionState::<2>::new(0).into_parts();
    /// parts.holders.upsert(SubscriberHolder {
    ///     client_id: 2,
    ///     caller_key: 2,
    ///     uses_peer: false,
    ///     remote_forwarding: false,
    ///     status: TopicRelation::Active,
    ///     window: ExpiryWindow::unbounded(),
    ///     last_sample_ms: None,
    /// })?;
    /// let state = SubscriptionState::from_parts(parts)?;
    ///
    /// // Direct last holder with no residual peer lease: no stop owed.
    /// assert!(!state.is_leave_stop_due(policy, 2, false));
    /// // Direct last holder with alive residual peer lease and no open stop: stop owed.
    /// assert!(state.is_leave_stop_due(policy, 2, true));
    /// # Ok(())
    /// # }
    /// ```
    #[must_use]
    pub fn is_leave_stop_due(
        &self,
        policy: TopicPolicy,
        caller_key: u64,
        lease_alive: bool,
    ) -> bool {
        let stop_open = matches!(
            &self.parts.active_stop,
            Some(a) if !matches!(a.lifecycle, AttemptPhase::Superseded)
        );
        let direct = if lease_alive & !stop_open {
            DirectRelease::ResidualLease
        } else {
            DirectRelease::NotNeeded
        };
        self.parts
            .holders
            .is_leave_stop_due(policy, caller_key, direct)
    }

    /// Decide the single v4 Unsubscribe owed when the last holder expires at `now_ms`
    /// (spec `expiryStopDue`); `lease_alive` reports whether a residual lease is alive.
    ///
    /// Compute `let effective_now = target_now_ms.max(state.now_ms());` once. Check
    /// lease liveness at `effective_now`, call this query at that same instant, then
    /// call [`SubscriptionState::age`] with `effective_now`. This query uses the supplied
    /// instant exactly because it cannot recompute the external lease. Asking after
    /// `age` loses the stop when the last holder has already been removed.
    #[must_use]
    pub fn is_expiry_stop_due(&self, policy: TopicPolicy, now_ms: u64, lease_alive: bool) -> bool {
        let holders = &self.parts.holders;
        let stop_open = matches!(&self.parts.active_stop, Some(a) if !matches!(a.lifecycle, AttemptPhase::Superseded));
        matches!(policy.version, RelayVersion::V4)
            & policy.remote
            & !holders.is_empty()
            & !holders.has_alive_holder(now_ms)
            & lease_alive
            & !stop_open
    }

    /// Age holders, calls, grant, and remote belief to `target_now_ms` without issuing a
    /// stop (spec `ageAll`); retires the Subscribe call when no peer demand survives.
    ///
    /// The clock never runs backwards: a target before [`SubscriptionState::now_ms`] ages
    /// to the current instant instead, as spec `step (.tick n)` does with `max n s.now`.
    ///
    /// Ask [`SubscriptionState::is_expiry_stop_due`] first. `age` drops the expired holders
    /// that decision depends on, and it does not report an owed Unsubscribe:
    ///
    /// ```
    /// use up_subscription_core::{
    ///     ExpiryWindow, RelayVersion, SubscriberHolder, SubscriptionState, TopicPolicy,
    ///     TopicRelation,
    /// };
    /// # fn main() -> Result<(), Box<dyn core::error::Error>> {
    /// let policy = TopicPolicy { version: RelayVersion::V4, remote: true, indefinite: false };
    /// let mut parts = SubscriptionState::<1>::new(900).into_parts();
    /// parts.holders.upsert(SubscriberHolder {
    ///     client_id: 7,
    ///     caller_key: 1,
    ///     uses_peer: true,
    ///     remote_forwarding: false,
    ///     status: TopicRelation::Active,
    ///     window: ExpiryWindow { expiry_ms: Some(1_000), period_ms: None },
    ///     last_sample_ms: None,
    /// })?;
    /// let mut state = SubscriptionState::from_parts(parts)?;
    ///
    /// let lease_alive = true;
    /// assert!(state.is_expiry_stop_due(policy, 1_001, lease_alive)); // send the Unsubscribe
    /// state.age(1_001);
    /// assert!(!state.is_expiry_stop_due(policy, 1_001, lease_alive)); // too late to ask
    ///
    /// state.age(100); // an earlier target leaves the clock where it is
    /// assert_eq!(state.now_ms(), 1_001);
    /// # Ok(())
    /// # }
    /// ```
    pub fn age(&mut self, target_now_ms: u64) {
        let t = if target_now_ms > self.parts.now_ms {
            target_now_ms
        } else {
            self.parts.now_ms
        };
        self.parts.holders.expire(t);
        let start = self.parts.current_start.take();
        let retained = if self.parts.holders.has_peer_demand() {
            start
        } else {
            None
        };
        let (current_start, start_ended) = age_slot(retained, t);
        let (active_stop, stop_ended) = age_slot(self.parts.active_stop.take(), t);
        self.parts.current_start = current_start;
        self.parts.active_stop = active_stop;
        self.parts.stop_debt.unresolved |= start_ended | stop_ended;
        self.parts.established = match self.parts.established {
            Some(grant) if grant.is_alive(t) => Some(grant),
            _ => None,
        };
        if matches!(self.parts.remote_status, TopicRelation::Active)
            & !self.parts.promised.is_alive(t)
        {
            self.parts.remote_status = TopicRelation::Off;
        }
        self.parts.now_ms = t;
    }

    /// Apply a correlated Subscribe response to peer holders and state (spec `fanout`).
    pub fn apply_fanout(&mut self, relation: TopicRelation, granted: ExpiryWindow) {
        self.parts.holders.set_peer_status(relation);
        self.parts.remote_status = relation;
        self.parts.established = if matches!(relation, TopicRelation::Active) {
            Some(granted)
        } else {
            None
        };
        self.parts.failed = false;
        self.parts.remote_pending = matches!(relation, TopicRelation::Pending);
    }

    /// Apply the service timer of `attempt_id` to every call (spec `step .timer`).
    pub fn fire_timer(&mut self, version: RelayVersion, attempt_id: u64) {
        let now = self.parts.now_ms;
        self.parts.current_start =
            time_out_slot(self.parts.current_start.take(), version, now, attempt_id);
        self.parts.active_stop =
            time_out_slot(self.parts.active_stop.take(), version, now, attempt_id);
    }

    /// Queue the timed-out call `attempt_id` for a retry decision (spec `step .queue`).
    pub fn queue_retry(&mut self, attempt_id: u64) {
        self.parts.current_start = queue_slot(self.parts.current_start.take(), attempt_id);
        self.parts.active_stop = queue_slot(self.parts.active_stop.take(), attempt_id);
    }

    /// Clear holders, calls, grants and stop debt, keeping transport order (spec `step .reset`).
    ///
    /// # Errors
    ///
    /// The state is unchanged on [`ResetError::PermissionDenied`] for a non-service
    /// caller and on [`ResetError::EpisodeExhausted`].
    pub fn reset(&mut self, caller: ResetCaller) -> Result<(), ResetError> {
        if !matches!(caller, ResetCaller::Service) {
            return Err(ResetError::PermissionDenied);
        }
        let Some(episode) = self.parts.episode.checked_add(1) else {
            return Err(ResetError::EpisodeExhausted);
        };
        self.parts.holders = HolderTable::new();
        self.parts.remote_status = TopicRelation::Off;
        self.parts.established = None;
        self.parts.promised = ExpiryWindow::unbounded();
        self.parts.episode = episode;
        self.parts.current_start = None;
        self.parts.active_stop = None;
        self.parts.stop_debt = StopDebt::cleared();
        self.parts.failed = false;
        self.parts.remote_pending = false;
        Ok(())
    }
}
