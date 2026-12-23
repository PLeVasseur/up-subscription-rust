// SPDX-License-Identifier: Apache-2.0
//! check-target-elf probe for up-subscription-core C2: opaque inputs keep the public operations in
//! the linked image, with the holder table and the subscription state at capacity `H = 4`.
//!
//! Called: every public function and method, `HolderTable::default`, and `==` on the 15 types
//! `ExpiryWindow`, `StopDebt`, `SubscriberHolder`, `TableFull`, `RelayVersion`, `RelayKind`,
//! `AuthorityClass`, `TopicRelation`, `TopicError`, `RelayError`, `StatusCodeError`,
//! `AttemptPhase`, `StateRefusal`, `ResetCaller` and `ResetError`.
//!
//! Not called: `==` on the other 11 public types (`HolderTable`, `TopicAddress`,
//! `TopicCheckRequest`, `TopicPolicy`, `RelayRequest`, `SubscriptionRelay`, `AttemptTiming`,
//! `RemoteAttempt`, `StateParts`, `StatePartsError`, `SubscriptionState`), and every `Debug`,
//! `Display`, `Error`, `Hash` and explicit `clone` impl. Host tests cover the comparisons, the
//! error text and the trait bounds. The figures hold for `H = 4` and for this image, whose memory
//! routines are the `uvh_mem` module below.

use core::hint::black_box;
use up_subscription_core::{
    is_valid_ttl, AttemptPhase, AttemptTiming, AuthorityClass, ExpiryWindow, HolderTable,
    RelayError, RelayKind, RelayRequest, RelayVersion, RemoteAttempt, ResetCaller, ResetError,
    StateRefusal, StatusCodeError, StopDebt, SubscriberHolder, SubscriptionRelay,
    SubscriptionState, TableFull, TopicAddress, TopicCheckRequest, TopicError, TopicPolicy,
    TopicRelation,
};

/// Capacity of the audited holder table and state.
const H: usize = 4;

fn window(expiry: u64, period: u32) -> ExpiryWindow {
    ExpiryWindow {
        expiry_ms: black_box(Some(expiry)),
        period_ms: black_box(Some(period)),
    }
}

fn holder(key: u64, w: ExpiryWindow) -> SubscriberHolder {
    SubscriberHolder {
        client_id: black_box(7),
        caller_key: key,
        uses_peer: black_box(true),
        remote_forwarding: black_box(true),
        status: black_box(TopicRelation::Active),
        window: w,
        last_sample_ms: black_box(None),
    }
}

#[no_mangle]
pub fn audit_expiry(a: ExpiryWindow, b: ExpiryWindow, now_ms: u64) -> ExpiryWindow {
    let _ = black_box(a.is_alive(now_ms));
    let _ = black_box(a.covers(b));
    let _ = black_box(a == b);
    let _ = black_box(ExpiryWindow::unbounded());
    let d = black_box(StopDebt::cleared());
    let _ = black_box(d == black_box(StopDebt::cleared()));
    a.merge(b)
}

#[no_mangle]
pub fn audit_relay(request: RelayRequest, code: Option<u64>) -> Option<SubscriptionRelay> {
    let v = request.version;
    let _ = black_box(v.major());
    let _ = black_box(v == black_box(RelayVersion::V3));
    let _ = black_box(request.kind.method_resource());
    let _ = black_box(request.kind.admits_window(request.window));
    let _ = black_box(request.kind == black_box(RelayKind::Unsubscribe));
    let a = request.local_authority;
    let _ = black_box((a.is_valid_host(), a.is_local(), a.is_wildcard(), a.is_named()));
    let _ = black_box(a == black_box(AuthorityClass::Invalid));
    let _ = black_box(TopicCheckRequest { version: v, topic: request.topic }.is_valid());
    let _ = black_box(TopicCheckRequest { version: v, topic: request.topic }.validate() == Err(TopicError::ZeroInstance));
    let _ = black_box(is_valid_ttl(request.ttl_ms));
    let rel = black_box(TopicRelation::Pending);
    let _ = black_box(rel.code(v));
    let _ = black_box(TopicRelation::from_code(v, code) == Some(rel));
    let _ = black_box(TopicRelation::try_from_code(v, code) == Err(StatusCodeError::Missing));
    let _ = black_box(SubscriptionRelay::try_build(request).is_err_and(|e| e == black_box(RelayError::ZeroTtl)));
    let relay = SubscriptionRelay::build(request)?;
    let _ = black_box((relay.version(), relay.kind(), relay.source_instance(), relay.sink_instance()));
    let _ = black_box(relay.topic());
    let _ = black_box((relay.major_version(), relay.sink_resource(), relay.ttl_ms(), relay.window()));
    Some(relay)
}

#[no_mangle]
pub fn audit_holders(key: u64, now_ms: u64, policy: TopicPolicy) -> HolderTable<H> {
    let mut t: HolderTable<H> = HolderTable::new();
    let w = window(black_box(1000), black_box(10));
    let h = holder(key, w);
    let _ = black_box(h.is_sample_due(policy.version, now_ms));
    let _ = black_box(h == holder(key.wrapping_add(1), w));
    let _ = black_box(t.upsert(h) == Err(TableFull));
    let _ = black_box(t.upsert(holder(key.wrapping_add(1), w)));
    let _ = black_box((t.len(), t.is_empty(), t.read_status(key), t.has_peer_demand()));
    let _ = black_box(t.has_alive_holder(now_ms));
    let _ = black_box(t.aggregate_peer_demand(policy));
    let _ = black_box(t.covers_peer_demand(now_ms, w));
    let _ = black_box(t.is_stop_due(policy, key));
    let _ = black_box(t.row(black_box(1)));
    t.set_peer_status(black_box(TopicRelation::Pending));
    let _ = black_box(t.remove(key));
    t.expire(now_ms);
    let _ = black_box(HolderTable::<H>::default());
    t
}

#[no_mangle]
pub fn audit_attempt(mut a: RemoteAttempt, version: RelayVersion, now_ms: u64) -> RemoteAttempt {
    let _ = black_box((a.attempt_id(), a.episode(), a.kind(), a.due_ms(), a.window()));
    let _ = black_box((a.phase(), a.sequence(), a.rpc_due_ms()));
    let _ = black_box(a.phase() == black_box(AttemptPhase::Queued));
    a.time_out(version, now_ms, a.attempt_id());
    a.queue(black_box(3));
    a.supersede();
    a
}

#[no_mangle]
pub fn audit_state(now_ms: u64, policy: TopicPolicy, caller: u16) -> SubscriptionState<H> {
    let mut s: SubscriptionState<H> = SubscriptionState::new(now_ms);
    let timing = AttemptTiming {
        timeout_ms: black_box(300_000),
        rpc_deadline_ms: black_box(300_000),
    };
    let w = window(black_box(5000), black_box(10));
    if let Some(a) = s.plan_attempt(black_box(RelayKind::Subscribe), timing, w) {
        let _ = black_box(s.is_attempt_required(&a));
        let a = audit_attempt(a, policy.version, now_ms);
        let mut parts = s.into_parts();
        parts.current_start = Some(a);
        parts.next_attempt_id = parts.next_attempt_id.saturating_add(1);
        parts.sequence = parts.sequence.saturating_add(1);
        let check = SubscriptionState::validate_parts(&parts);
        let _ = black_box(check == Err(StateRefusal::StopSlotKind));
        let _ = black_box(check == Err(StateRefusal::StopSlotEpisode));
        s = match SubscriptionState::from_parts(parts) {
            Ok(s) => s,
            Err(e) => {
                let _ = black_box(e.refusal == StateRefusal::StartSlotKind);
                let _ = black_box(e.refusal == StateRefusal::StartSlotEpisode);
                let _ = black_box(e.parts.holders.len());
                SubscriptionState::new(now_ms)
            }
        };
    }
    let incoming = audit_holders(black_box(1), now_ms, policy);
    let _ = black_box(s.live_start().is_some());
    let _ = black_box((s.has_stop_debt(), s.needs_remote_start(policy, &incoming)));
    let _ = black_box(s.is_expiry_stop_due(policy, now_ms, black_box(true)));
    let _ = black_box((s.now_ms(), s.holders().len(), s.remote_status(), s.established()));
    let _ = black_box((s.promised(), s.episode(), s.next_attempt_id(), s.stop_debt()));
    let _ = black_box((s.current_start().is_some(), s.active_stop().is_some()));
    let _ = black_box((s.next_stop_cmd(), s.failed(), s.remote_pending(), s.sequence()));
    let _ = black_box(s.peer_sequence());
    s.age(now_ms.wrapping_add(black_box(1)));
    s.apply_fanout(black_box(TopicRelation::Active), w);
    s.fire_timer(policy.version, black_box(0));
    s.queue_retry(black_box(0));
    match s.reset(ResetCaller::from_caller_type(caller)) {
        Ok(()) => {}
        Err(e) => {
            let _ = black_box(e == ResetError::PermissionDenied);
            let _ = black_box(ResetCaller::from_caller_type(caller) == ResetCaller::Other);
        }
    }
    s
}

/// Entry driven by the harness runtime; `black_box` keeps every probe live.
pub fn uvh_audit_entry() {
    let a = window(black_box(1000), black_box(10));
    let b = window(black_box(2000), black_box(5));
    let _ = black_box(audit_expiry(a, b, black_box(999)));
    let topic = TopicAddress {
        authority: black_box(AuthorityClass::Named),
        authority_key: black_box(2),
        service: black_box(1),
        instance_id: black_box(1),
        major: black_box(1),
        resource: black_box(0x8000),
    };
    let request = RelayRequest {
        version: black_box(RelayVersion::V4),
        kind: black_box(RelayKind::Subscribe),
        local_authority: black_box(AuthorityClass::Named),
        local_authority_key: black_box(1),
        source_instance: black_box(1),
        sink_instance: black_box(2),
        topic,
        window: a,
        ttl_ms: black_box(1000),
    };
    let _ = black_box(audit_relay(request, black_box(Some(2))));
    let policy = TopicPolicy {
        version: black_box(RelayVersion::V4),
        remote: black_box(true),
        indefinite: black_box(false),
    };
    let _ = black_box(audit_state(black_box(5), policy, black_box(0)));
}

/// Freestanding memory routines for the audited image: the platform runtime the safety core
/// requires (`memcpy`/`memset` and the ARM EABI `__aeabi_mem*` entry points). Outside the
/// production crate, which forbids unsafe code.
///
/// Each routine is a volatile byte loop. LLVM cannot turn a volatile loop back into a
/// `memcpy`/`memset` libcall, and no entry point calls another libcall-named symbol, so there is
/// no recursion and every routine is a leaf with a `.stack_sizes` record. Copies move each byte
/// as a `MaybeUninit<u8>`, so an uninitialized source byte (struct padding, the inactive part
/// of an enum) is copied as it is and never read as a `u8` value.
///
/// The entry points follow the C and ARM run-time ABI contracts their callers (compiler-emitted
/// aggregate moves and fills) rely on. Each is exported once per image (`#[no_mangle]`), and the
/// image is single-threaded.
#[allow(unsafe_code)]
#[deny(unsafe_op_in_unsafe_fn)]
pub mod uvh_mem {
    use core::mem::MaybeUninit;
    use core::ptr::{read_volatile, write_volatile};

    /// Copy `n` bytes from `src` to `dst`, preserving each byte's initialization state.
    ///
    /// # Safety
    ///
    /// `src` must be valid for reads and `dst` valid for writes of `n` bytes, the two ranges
    /// must not overlap, and no other access to either range may run during the copy.
    #[inline(always)]
    unsafe fn uvh_copy(dst: *mut u8, src: *const u8, n: usize) {
        let dst = dst.cast::<MaybeUninit<u8>>();
        let src = src.cast::<MaybeUninit<u8>>();
        let mut i = 0usize;
        while i < n {
            // SAFETY: `i < n`, so both offsets lie inside the ranges the caller guarantees
            // valid, and an in-bounds offset of an allocation fits in `isize`. `MaybeUninit<u8>`
            // has alignment 1 and every byte, initialized or not, is a valid value of it, so the
            // volatile read produces a valid value and the volatile write stores it unchanged.
            // The ranges do not overlap and nothing else accesses them, so no write clobbers a
            // byte that is read later.
            unsafe { write_volatile(dst.add(i), read_volatile(src.add(i))) };
            i = i.wrapping_add(1);
        }
    }

    /// Store `c` into each of the `n` bytes at `dst`.
    ///
    /// # Safety
    ///
    /// `dst` must be valid for writes of `n` bytes, and no other access to the range may run
    /// during the fill.
    #[inline(always)]
    unsafe fn uvh_fill(dst: *mut u8, c: u8, n: usize) {
        let mut i = 0usize;
        while i < n {
            // SAFETY: `i < n`, so the offset lies inside the range the caller guarantees valid
            // for writes; `u8` has alignment 1 and `c` is an initialized `u8`. The old byte is
            // never read.
            unsafe { write_volatile(dst.add(i), c) };
            i = i.wrapping_add(1);
        }
    }

    /// C `memcpy`: copy `n` bytes and return `dst`.
    ///
    /// # Safety
    ///
    /// As for [`uvh_copy`]: `src` readable and `dst` writable for `n` bytes, non-overlapping,
    /// with no concurrent access.
    #[no_mangle]
    pub unsafe extern "C" fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8 {
        // SAFETY: the caller upholds the `memcpy` contract, which is `uvh_copy`'s contract.
        unsafe { uvh_copy(dst, src, n) };
        dst
    }

    /// C `memset`: store the low byte of `c` into `n` bytes and return `dst`.
    ///
    /// # Safety
    ///
    /// As for [`uvh_fill`]: `dst` writable for `n` bytes, with no concurrent access.
    #[no_mangle]
    pub unsafe extern "C" fn memset(dst: *mut u8, c: i32, n: usize) -> *mut u8 {
        // SAFETY: the caller upholds the `memset` contract, which is `uvh_fill`'s contract.
        unsafe { uvh_fill(dst, c as u8, n) };
        dst
    }

    /// ARM EABI `__aeabi_memcpy` (and the 4- and 8-byte aligned variants): `memcpy` without
    /// a return value.
    ///
    /// # Safety
    ///
    /// As for [`memcpy`].
    #[cfg(target_arch = "arm")]
    #[no_mangle]
    pub unsafe extern "C" fn __aeabi_memcpy(dst: *mut u8, src: *const u8, n: usize) {
        // SAFETY: the caller upholds the `memcpy` contract.
        unsafe { uvh_copy(dst, src, n) };
    }

    /// ARM EABI `__aeabi_memcpy4`; the extra alignment guarantee is not needed.
    ///
    /// # Safety
    ///
    /// As for [`memcpy`].
    #[cfg(target_arch = "arm")]
    #[no_mangle]
    pub unsafe extern "C" fn __aeabi_memcpy4(dst: *mut u8, src: *const u8, n: usize) {
        // SAFETY: the caller upholds the `memcpy` contract.
        unsafe { uvh_copy(dst, src, n) };
    }

    /// ARM EABI `__aeabi_memcpy8`; the extra alignment guarantee is not needed.
    ///
    /// # Safety
    ///
    /// As for [`memcpy`].
    #[cfg(target_arch = "arm")]
    #[no_mangle]
    pub unsafe extern "C" fn __aeabi_memcpy8(dst: *mut u8, src: *const u8, n: usize) {
        // SAFETY: the caller upholds the `memcpy` contract.
        unsafe { uvh_copy(dst, src, n) };
    }

    /// ARM EABI `__aeabi_memset`: length before value, no return value.
    ///
    /// # Safety
    ///
    /// As for [`memset`].
    #[cfg(target_arch = "arm")]
    #[no_mangle]
    pub unsafe extern "C" fn __aeabi_memset(dst: *mut u8, n: usize, c: i32) {
        // SAFETY: the caller upholds the `memset` contract.
        unsafe { uvh_fill(dst, c as u8, n) };
    }

    /// ARM EABI `__aeabi_memset4`; the extra alignment guarantee is not needed.
    ///
    /// # Safety
    ///
    /// As for [`memset`].
    #[cfg(target_arch = "arm")]
    #[no_mangle]
    pub unsafe extern "C" fn __aeabi_memset4(dst: *mut u8, n: usize, c: i32) {
        // SAFETY: the caller upholds the `memset` contract.
        unsafe { uvh_fill(dst, c as u8, n) };
    }

    /// ARM EABI `__aeabi_memset8`; the extra alignment guarantee is not needed.
    ///
    /// # Safety
    ///
    /// As for [`memset`].
    #[cfg(target_arch = "arm")]
    #[no_mangle]
    pub unsafe extern "C" fn __aeabi_memset8(dst: *mut u8, n: usize, c: i32) {
        // SAFETY: the caller upholds the `memset` contract.
        unsafe { uvh_fill(dst, c as u8, n) };
    }

    /// ARM EABI `__aeabi_memclr`: `memset` with zero.
    ///
    /// # Safety
    ///
    /// As for [`memset`].
    #[cfg(target_arch = "arm")]
    #[no_mangle]
    pub unsafe extern "C" fn __aeabi_memclr(dst: *mut u8, n: usize) {
        // SAFETY: the caller upholds the `memset` contract.
        unsafe { uvh_fill(dst, 0, n) };
    }

    /// ARM EABI `__aeabi_memclr4`; the extra alignment guarantee is not needed.
    ///
    /// # Safety
    ///
    /// As for [`memset`].
    #[cfg(target_arch = "arm")]
    #[no_mangle]
    pub unsafe extern "C" fn __aeabi_memclr4(dst: *mut u8, n: usize) {
        // SAFETY: the caller upholds the `memset` contract.
        unsafe { uvh_fill(dst, 0, n) };
    }

    /// ARM EABI `__aeabi_memclr8`; the extra alignment guarantee is not needed.
    ///
    /// # Safety
    ///
    /// As for [`memset`].
    #[cfg(target_arch = "arm")]
    #[no_mangle]
    pub unsafe extern "C" fn __aeabi_memclr8(dst: *mut u8, n: usize) {
        // SAFETY: the caller upholds the `memset` contract.
        unsafe { uvh_fill(dst, 0, n) };
    }
}
