// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Contributors to the Eclipse uProtocol Project

//! Holder tables, remote attempts, and subscription state transitions.

use up_subscription_core::{
    AttemptPhase, AttemptTiming, ExpiryWindow, HolderTable as Table, RelayKind, RelayVersion,
    RemoteAttempt, ResetCaller, ResetError, StateParts as Parts, StateRefusal, StopDebt,
    SubscriberHolder, SubscriptionState as State, TableFull, TopicPolicy, TopicRelation,
};

/// Capacity of the tables these scenarios use (the code is generic; see `capacities.rs`).
const HOLDER_TABLE_CAPACITY: usize = 4;
type HolderTable = Table<HOLDER_TABLE_CAPACITY>;
type StateParts = Parts<HOLDER_TABLE_CAPACITY>;
type SubscriptionState = State<HOLDER_TABLE_CAPACITY>;

const V4_REMOTE: TopicPolicy = TopicPolicy {
    version: RelayVersion::V4,
    remote: true,
    indefinite: false,
};
const V3_REMOTE: TopicPolicy = TopicPolicy {
    version: RelayVersion::V3,
    remote: true,
    indefinite: false,
};
const TIMING: AttemptTiming = AttemptTiming {
    timeout_ms: 300,
    rpc_deadline_ms: 500,
};

fn window(expiry_ms: Option<u64>, period_ms: Option<u32>) -> ExpiryWindow {
    ExpiryWindow {
        expiry_ms,
        period_ms,
    }
}

/// Assemble a state from valid fixtures.
#[cfg(test)]
fn state(parts: StateParts) -> SubscriptionState {
    SubscriptionState::from_parts(parts).expect("invalid state fixture")
}

fn holder(key: u32, uses_peer: bool, status: TopicRelation, w: ExpiryWindow) -> SubscriberHolder {
    SubscriberHolder {
        client_id: key,
        caller_key: u64::from(key),
        uses_peer,
        remote_forwarding: uses_peer,
        status,
        window: w,
        last_sample_ms: None,
    }
}

fn table(rows: &[SubscriberHolder]) -> HolderTable {
    let mut t = HolderTable::new();
    for row in rows.iter().rev() {
        assert!(t.upsert(*row).is_ok());
    }
    t
}

fn rows(t: &HolderTable) -> Vec<SubscriberHolder> {
    (0..HOLDER_TABLE_CAPACITY)
        .filter_map(|i| t.row(i))
        .collect()
}

/// A state at `now_ms` with the given counters, used to allocate attempts.
fn base(now_ms: u64, episode: u64, next: u64, holders: HolderTable) -> StateParts {
    let mut parts = SubscriptionState::new(now_ms).into_parts();
    parts.episode = episode;
    parts.next_attempt_id = next;
    parts.sequence = next.wrapping_add(40);
    parts.holders = holders;
    parts
}

#[cfg(test)]
fn attempt(kind: RelayKind, now_ms: u64, episode: u64, id: u64) -> RemoteAttempt {
    state(base(now_ms, episode, id, HolderTable::new()))
        .plan_attempt(kind, TIMING, window(Some(9_000), Some(50)))
        .expect("valid attempt fixture")
}

/// Drive a fresh attempt to `phase` through the public transitions only.
fn attempt_in(kind: RelayKind, phase: AttemptPhase, episode: u64, id: u64) -> RemoteAttempt {
    let mut a = attempt(kind, 100, episode, id);
    match phase {
        AttemptPhase::Live => {}
        AttemptPhase::TimedOut | AttemptPhase::Queued => {
            a.time_out(RelayVersion::V4, a.due_ms(), id);
            if phase == AttemptPhase::Queued {
                a.queue(id);
            }
        }
        AttemptPhase::Superseded => a.supersede(),
    }
    a
}

#[test]
fn holder_table_operations() {
    let w = window(Some(50), Some(10));
    let a = holder(1, true, TopicRelation::Active, w);
    let b = holder(2, false, TopicRelation::Active, window(Some(500), None));
    let mut t = table(&[a, b]);
    assert_eq!(
        (t.len(), t.is_empty(), HolderTable::default().is_empty()),
        (2, false, true)
    );
    assert!(t.read_status(1) == TopicRelation::Active && t.read_status(9) == TopicRelation::Off);
    assert!(t.has_peer_demand() && !table(&[b]).has_peer_demand());
    assert!(t.has_alive_holder(500) && !t.has_alive_holder(501));
    assert!(t.aggregate_peer_demand(V4_REMOTE) == w);
    assert!(
        t.aggregate_peer_demand(TopicPolicy {
            indefinite: true,
            ..V4_REMOTE
        }) == window(None, Some(10))
    );
    assert!(HolderTable::new().aggregate_peer_demand(V4_REMOTE) == ExpiryWindow::unbounded());
    assert!(
        t.covers_peer_demand(50, window(Some(50), Some(10)))
            && !t.covers_peer_demand(51, window(Some(50), Some(10)))
    );
    assert!(!t.covers_peer_demand(0, window(Some(40), Some(10))));

    // Renewal replaces the keyed row and moves it first; a fifth caller is refused unchanged.
    assert!(t
        .upsert(SubscriberHolder {
            status: TopicRelation::Pending,
            ..b
        })
        .is_ok());
    assert!(rows(&t).first().map(|h| h.caller_key) == Some(2) && t.len() == 2);
    for k in 3..=4 {
        assert!(t.upsert(holder(k, false, TopicRelation::Off, w)).is_ok());
    }
    assert!(t.upsert(holder(5, true, TopicRelation::Off, w)) == Err(TableFull));
    assert_eq!(t.len(), 4);
    assert!(t.upsert(holder(3, true, TopicRelation::Off, w)).is_ok());
    assert!(t.remove(3).is_some_and(|h| h.uses_peer) && t.remove(3).is_none() && t.len() == 3);

    t.set_peer_status(TopicRelation::Pending);
    assert!(t.read_status(1) == TopicRelation::Pending && t.read_status(4) == TopicRelation::Off);
    t.expire(51);
    assert!(t.read_status(1) == TopicRelation::Off && t.len() == 1 && t.row(9).is_none());
}

#[test]
fn stop_decisions_use_membership_and_survivors() {
    let w = window(None, None);
    let peer = |k, status| holder(k, true, status, w);
    let state_with = |rows: &[SubscriberHolder], stop_phase: Option<AttemptPhase>| {
        let mut parts = base(0, 1, 5, table(rows));
        parts.active_stop = stop_phase.map(|ph| attempt_in(RelayKind::Unsubscribe, ph, 1, 4));
        state(parts)
    };
    // Peer branch is preserved identically regardless of `lease_alive` or `active_stop`.
    for lease_alive in [false, true] {
        for stop_phase in [
            None,
            Some(AttemptPhase::Live),
            Some(AttemptPhase::TimedOut),
            Some(AttemptPhase::Queued),
            Some(AttemptPhase::Superseded),
        ] {
            for (status, alone, with_survivor_v3, with_survivor_v4) in [
                (TopicRelation::Active, true, false, false),
                (TopicRelation::Pending, true, true, false),
                (TopicRelation::Off, false, false, false),
            ] {
                assert_eq!(
                    state_with(&[peer(1, status)], stop_phase).is_leave_stop_due(
                        V4_REMOTE,
                        1,
                        lease_alive
                    ),
                    alone
                );
                let shared = state_with(
                    &[peer(1, status), holder(2, false, TopicRelation::Active, w)],
                    stop_phase,
                );
                assert_eq!(
                    shared.is_leave_stop_due(V3_REMOTE, 1, lease_alive),
                    with_survivor_v3
                );
                assert_eq!(
                    shared.is_leave_stop_due(V4_REMOTE, 1, lease_alive),
                    with_survivor_v4
                );
            }
            let lone = state_with(&[peer(1, TopicRelation::Active)], stop_phase);
            assert!(!lone.is_leave_stop_due(V4_REMOTE, 9, lease_alive));
            assert!(!lone.is_leave_stop_due(
                TopicPolicy {
                    remote: false,
                    ..V4_REMOTE
                },
                1,
                lease_alive
            ));
        }
    }
}

#[test]
fn direct_last_holder_residual_lease_leave_stop_decision() {
    let w = window(None, None);
    let direct_row = |status| holder(2, false, status, w);
    let state_with = |rows: &[SubscriberHolder], stop_phase: Option<AttemptPhase>| {
        let mut parts = base(0, 1, 5, table(rows));
        parts.active_stop = stop_phase.map(|ph| attempt_in(RelayKind::Unsubscribe, ph, 1, 4));
        state(parts)
    };

    // Direct last holder with no residual peer lease (`alone`): NO stop;
    // with alive residual peer lease and no open stop (`mixed`): STOP OWED
    // regardless of the departing direct holder's own relation status.
    for status in [
        TopicRelation::Off,
        TopicRelation::Pending,
        TopicRelation::Active,
    ] {
        let alone_or_mixed = state_with(&[direct_row(status)], None);
        assert!(!alone_or_mixed.is_leave_stop_due(V4_REMOTE, 2, false));
        assert!(alone_or_mixed.is_leave_stop_due(V4_REMOTE, 2, true));
    }

    let direct = direct_row(TopicRelation::Active);
    let alone_or_mixed = state_with(&[direct], None);

    // Outstanding non-superseded stop blocks a duplicate stop on direct last holder.
    for open_phase in [
        AttemptPhase::Live,
        AttemptPhase::TimedOut,
        AttemptPhase::Queued,
    ] {
        let with_open_stop = state_with(&[direct], Some(open_phase));
        assert!(!with_open_stop.is_leave_stop_due(V4_REMOTE, 2, true));
        assert!(!with_open_stop.is_leave_stop_due(V4_REMOTE, 2, false));
    }

    // Superseded stop does NOT satisfy the residual lease: stop IS still owed.
    let with_superseded_stop = state_with(&[direct], Some(AttemptPhase::Superseded));
    assert!(with_superseded_stop.is_leave_stop_due(V4_REMOTE, 2, true));
    assert!(!with_superseded_stop.is_leave_stop_due(V4_REMOTE, 2, false));

    // Any surviving holder (direct or peer) blocks the v4 stop.
    let with_direct_survivor =
        state_with(&[direct, holder(3, false, TopicRelation::Active, w)], None);
    assert!(!with_direct_survivor.is_leave_stop_due(V4_REMOTE, 2, true));
    let with_peer_survivor = state_with(&[direct, holder(1, true, TopicRelation::Active, w)], None);
    assert!(!with_peer_survivor.is_leave_stop_due(V4_REMOTE, 2, true));

    // V3, local topic (`remote = false`), and non-member never fire the v4 direct-last release.
    assert!(!alone_or_mixed.is_leave_stop_due(V3_REMOTE, 2, true));
    assert!(!alone_or_mixed.is_leave_stop_due(
        TopicPolicy {
            remote: false,
            ..V4_REMOTE
        },
        2,
        true
    ));
    assert!(!alone_or_mixed.is_leave_stop_due(V4_REMOTE, 99, true));
}

#[test]
fn sampling_honours_period_only_across_forwarding_boundary_in_v4() {
    let w = window(None, None);
    // Sampling honours the period only across a forwarding boundary in v4.
    let mut h = holder(1, true, TopicRelation::Active, window(None, Some(10)));
    assert!(h.is_sample_due(RelayVersion::V4, 0));
    h.last_sample_ms = Some(100);
    assert!(!h.is_sample_due(RelayVersion::V4, 109) && h.is_sample_due(RelayVersion::V4, 110));
    assert!(h.is_sample_due(RelayVersion::V3, 101));
    assert!(SubscriberHolder {
        remote_forwarding: false,
        ..h
    }
    .is_sample_due(RelayVersion::V4, 101));
    assert!(!SubscriberHolder {
        status: TopicRelation::Pending,
        ..h
    }
    .is_sample_due(RelayVersion::V4, 500));
    assert!(!SubscriberHolder {
        last_sample_ms: Some(u64::MAX),
        ..h
    }
    .is_sample_due(RelayVersion::V4, u64::MAX));
    assert!(SubscriberHolder { window: w, ..h }.is_sample_due(RelayVersion::V4, 100));
}

#[test]
fn attempts_keep_identity_and_follow_phases() {
    let a = attempt(RelayKind::Subscribe, 100, 3, 7);
    assert_eq!(
        (
            a.attempt_id(),
            a.episode(),
            a.due_ms(),
            a.rpc_due_ms(),
            a.sequence()
        ),
        (7, 3, 400, 600, 47)
    );
    assert!(
        a.kind() == RelayKind::Subscribe
            && a.phase() == AttemptPhase::Live
            && a.window() == window(Some(9_000), Some(50))
    );
    let near_end = state(base(u64::MAX - 400, 0, 0, HolderTable::new()));
    assert!(near_end
        .plan_attempt(RelayKind::Subscribe, TIMING, window(None, None))
        .is_none());

    // v3 waits one tick past the due time; the wrong id and a non-live phase are ignored.
    let mut v3 = attempt(RelayKind::Unsubscribe, 100, 1, 1);
    v3.time_out(RelayVersion::V3, 400, 1);
    assert!(v3.phase() == AttemptPhase::Live);
    v3.time_out(RelayVersion::V3, 401, 2);
    assert!(v3.phase() == AttemptPhase::Live);
    v3.time_out(RelayVersion::V3, 401, 1);
    assert!(v3.phase() == AttemptPhase::TimedOut);
    v3.queue(2);
    assert!(v3.phase() == AttemptPhase::TimedOut);
    v3.queue(1);
    assert!(v3.phase() == AttemptPhase::Queued && v3.rpc_due_ms() == 600 && v3.due_ms() == 400);
    v3.time_out(RelayVersion::V4, u64::MAX, 1);
    assert!(v3.phase() == AttemptPhase::Queued);

    // `supersede` only ends live stops; every other kind/phase pair is unchanged.
    let phases = [
        AttemptPhase::Live,
        AttemptPhase::TimedOut,
        AttemptPhase::Queued,
        AttemptPhase::Superseded,
    ];
    for kind in [RelayKind::Subscribe, RelayKind::Unsubscribe] {
        for phase in phases {
            if kind == RelayKind::Subscribe && phase == AttemptPhase::Superseded {
                continue; // no public transition supersedes a Subscribe, matching the spec
            }
            let mut x = attempt_in(kind, phase, 1, 4);
            assert!(x.phase() == phase);
            x.supersede();
            let expect = if kind == RelayKind::Unsubscribe && phase == AttemptPhase::Live {
                AttemptPhase::Superseded
            } else {
                phase
            };
            assert!(x.phase() == expect && x.rpc_due_ms() == 600);
        }
    }
}

#[test]
fn state_construction_and_queries() {
    let s = SubscriptionState::new(5);
    assert!(s.now_ms() == 5 && s.holders().is_empty() && s.remote_status() == TopicRelation::Off);
    assert!(s.established().is_none() && s.promised() == ExpiryWindow::unbounded());
    assert!(
        s.episode() == 0
            && s.next_attempt_id() == 0
            && s.current_start().is_none()
            && s.active_stop().is_none()
    );
    assert!(
        s.stop_debt() == StopDebt::cleared()
            && s.next_stop_cmd() == 0
            && !s.failed()
            && !s.remote_pending()
    );
    assert!(
        s.sequence() == 0
            && s.peer_sequence().is_none()
            && !s.has_stop_debt()
            && s.live_start().is_none()
    );

    // The slots reject the other kind.
    let mut wrong = base(0, 1, 0, HolderTable::new());
    wrong.current_start = Some(attempt(RelayKind::Unsubscribe, 0, 1, 1));
    assert_eq!(
        SubscriptionState::validate_parts(&wrong),
        Err(StateRefusal::StartSlotKind)
    );
    assert!(SubscriptionState::from_parts(wrong)
        .is_err_and(|e| e.refusal == StateRefusal::StartSlotKind));
    let mut wrong = base(0, 1, 0, HolderTable::new());
    wrong.active_stop = Some(attempt(RelayKind::Subscribe, 0, 1, 1));
    assert_eq!(
        SubscriptionState::validate_parts(&wrong),
        Err(StateRefusal::StopSlotKind)
    );
    assert!(SubscriptionState::from_parts(wrong)
        .is_err_and(|e| e.refusal == StateRefusal::StopSlotKind));

    let peers = || {
        table(&[holder(
            1,
            true,
            TopicRelation::Pending,
            window(Some(1_000), Some(100)),
        )])
    };
    let mut parts = base(100, 1, 9, peers());
    parts.current_start = Some(attempt(RelayKind::Subscribe, 100, 1, 8));
    let s = state(parts);
    assert!(s.live_start().is_some_and(|a| a.attempt_id() == 8));
    assert!(!s.needs_remote_start(V4_REMOTE, &peers()));
    let wider = table(&[holder(
        1,
        true,
        TopicRelation::Pending,
        window(Some(10_000), Some(100)),
    )]);
    assert!(s.needs_remote_start(V4_REMOTE, &wider));
    assert!(!s.needs_remote_start(
        TopicPolicy {
            remote: false,
            ..V4_REMOTE
        },
        &wider
    ));
    assert!(!s.needs_remote_start(V4_REMOTE, &HolderTable::new()));
    let current = s.current_start().map(|a| s.is_attempt_required(a));
    assert_eq!(current, Some(true));

    // An outstanding stop is debt, forces a fresh Subscribe, and stays required when queued.
    let mut parts = base(100, 1, 9, peers());
    parts.current_start = Some(attempt(RelayKind::Subscribe, 100, 1, 8));
    parts.active_stop = Some(attempt_in(
        RelayKind::Unsubscribe,
        AttemptPhase::Queued,
        1,
        6,
    ));
    let s = state(parts);
    assert!(s.has_stop_debt() && s.needs_remote_start(V4_REMOTE, &peers()));
    assert_eq!(
        s.active_stop().map(|a| s.is_attempt_required(a)),
        Some(true)
    );
    let gone = attempt(RelayKind::Subscribe, 100, 0, 3);
    assert!(!s.is_attempt_required(&gone));
    let mut superseded = attempt(RelayKind::Unsubscribe, 100, 1, 5);
    superseded.supersede();
    assert!(!s.is_attempt_required(&superseded));

    let mut parts = base(100, 1, 9, peers());
    parts.stop_debt.pending_stop_count = 1;
    let pending = state(parts);
    assert!(pending.has_stop_debt());

    // v4 last-holder expiry release.
    let s = state(base(0, 1, 0, peers()));
    assert!(s.is_expiry_stop_due(V4_REMOTE, 1_001, true));
    assert!(
        !s.is_expiry_stop_due(V4_REMOTE, 1_000, true)
            && !s.is_expiry_stop_due(V4_REMOTE, 1_001, false)
    );
    assert!(!s.is_expiry_stop_due(V3_REMOTE, 1_001, true));
    let mut parts = base(0, 1, 3, peers());
    parts.active_stop = Some(attempt(RelayKind::Unsubscribe, 0, 1, 2));
    let open_stop = state(parts);
    assert!(!open_stop.is_expiry_stop_due(V4_REMOTE, 1_001, true));
    let mut parts = base(0, 1, 3, peers());
    parts.active_stop = Some(attempt_in(
        RelayKind::Unsubscribe,
        AttemptPhase::Superseded,
        1,
        2,
    ));
    let ended_stop = state(parts);
    assert!(ended_stop.is_expiry_stop_due(V4_REMOTE, 1_001, true));
}

#[test]
fn state_transitions_keep_every_other_field() {
    let peers = || {
        table(&[holder(
            1,
            true,
            TopicRelation::Pending,
            window(Some(1_000), Some(10)),
        )])
    };
    let fresh = |now| {
        let mut parts = base(now, 2, 9, peers());
        parts.current_start = Some(attempt(RelayKind::Subscribe, 100, 2, 8));
        parts.active_stop = Some(attempt_in(
            RelayKind::Unsubscribe,
            AttemptPhase::Superseded,
            2,
            6,
        ));
        parts.established = Some(window(Some(700), None));
        parts.promised = window(Some(800), None);
        parts.remote_status = TopicRelation::Active;
        parts.stop_debt = StopDebt {
            unresolved: false,
            pending_stop_count: 2,
            latest_confirmed: true,
        };
        parts.next_stop_cmd = 11;
        parts.failed = true;
        parts.remote_pending = true;
        parts.peer_sequence = Some(3);
        state(parts)
    };
    let unchanged = |s: &SubscriptionState| {
        (
            s.episode(),
            s.next_attempt_id(),
            s.next_stop_cmd(),
            s.sequence(),
            s.peer_sequence(),
        ) == (2, 9, 11, 49, Some(3))
    };

    // Ageing past the superseded stop's due time ends it as unresolved debt and expires
    // the grant, the promise, and the remote belief; the live start survives with its holder.
    let mut s = fresh(100);
    s.age(801);
    assert!(s.now_ms() == 801 && s.active_stop().is_none() && s.stop_debt().unresolved);
    assert!(s.stop_debt().pending_stop_count == 2 && s.stop_debt().latest_confirmed);
    assert!(
        s.current_start().is_some()
            && s.established().is_none()
            && s.remote_status() == TopicRelation::Off
    );
    assert!(s.failed() && s.remote_pending() && unchanged(&s) && s.holders().len() == 1);
    // Once no peer demand survives, the Subscribe call is retired.
    s.age(1_001);
    assert!(s.current_start().is_none() && s.holders().is_empty());

    // An earlier target ages to the current instant: nothing that has expired comes back.
    let mut s = fresh(801);
    s.age(100);
    let mut same = fresh(801);
    same.age(801);
    assert!(s == same && s.now_ms() == 801 && s.established().is_none());

    // A timer and a queue request touch only the matching call.
    let mut s = fresh(400);
    s.fire_timer(RelayVersion::V4, 8);
    assert!(s
        .current_start()
        .is_some_and(|a| a.phase() == AttemptPhase::TimedOut));
    assert!(s
        .active_stop()
        .is_some_and(|a| a.phase() == AttemptPhase::Superseded));
    s.queue_retry(8);
    assert!(
        s.current_start()
            .is_some_and(|a| a.phase() == AttemptPhase::Queued)
            && s.live_start().is_none()
    );
    assert!(unchanged(&s) && s.failed());

    // Fanout updates peer rows and the grant only.
    let mut s = fresh(100);
    s.apply_fanout(TopicRelation::Active, window(Some(900), None));
    assert!(
        s.holders().read_status(1) == TopicRelation::Active
            && s.established() == Some(window(Some(900), None))
    );
    assert!(!s.failed() && !s.remote_pending() && unchanged(&s) && s.active_stop().is_some());
    s.apply_fanout(TopicRelation::Pending, window(None, None));
    assert!(
        s.remote_pending()
            && s.established().is_none()
            && s.remote_status() == TopicRelation::Pending
    );

    // Reset: refused callers and an exhausted episode leave the state untouched.
    let mut s = fresh(100);
    assert!(s.reset(ResetCaller::from_caller_type(3)) == Err(ResetError::PermissionDenied));
    assert!(s.episode() == 2 && s.current_start().is_some() && s.holders().len() == 1);
    assert!(s.reset(ResetCaller::Service).is_ok());
    assert!(
        s.episode() == 3
            && s.holders().is_empty()
            && s.current_start().is_none()
            && s.active_stop().is_none()
    );
    assert!(
        s.stop_debt() == StopDebt::cleared()
            && s.established().is_none()
            && s.promised() == ExpiryWindow::unbounded()
    );
    assert!(!s.failed() && !s.remote_pending() && s.remote_status() == TopicRelation::Off);
    assert!(
        (
            s.now_ms(),
            s.next_attempt_id(),
            s.next_stop_cmd(),
            s.sequence(),
            s.peer_sequence()
        ) == (100, 9, 11, 49, Some(3))
    );
    let mut parts = base(0, u64::MAX, 0, peers());
    parts.next_stop_cmd = 4;
    let mut exhausted = state(parts);
    assert!(exhausted.reset(ResetCaller::Service) == Err(ResetError::EpisodeExhausted));
    assert!(exhausted.episode() == u64::MAX && exhausted.holders().len() == 1);
}

#[test]
fn s2_b1_cross_generation_and_boundary_invariants() {
    use RelayKind::{Subscribe, Unsubscribe};
    use StateRefusal::*;
    let peer = holder(7, true, TopicRelation::Pending, ExpiryWindow::unbounded());

    // Reproduce P1 through the public preview. Even when both counters have
    // advanced, neither a stale nor a future attempt belongs in the slot.
    for (kind, refusal) in [
        (Subscribe, StartSlotEpisode),
        (Unsubscribe, StopSlotEpisode),
    ] {
        for (issued, restored) in [(0, 7), (7, 0)] {
            let make = || {
                let mut p = SubscriptionState::new(10).into_parts();
                p.episode = issued;
                let s = state(p);
                let plan = s.plan_attempt(kind, TIMING, ExpiryWindow::unbounded());
                let mut p = s.into_parts();
                assert!(p.holders.upsert(peer).is_ok());
                match kind {
                    Subscribe => p.current_start = plan,
                    Unsubscribe => p.active_stop = plan,
                }
                p.episode = restored;
                p.next_attempt_id = 1;
                p.sequence = 1;
                p
            };
            let error = SubscriptionState::from_parts(make())
                .expect_err("cross-episode state parts must be refused");
            assert_eq!(error.refusal, refusal);
            assert_eq!(error.parts, make());
            let mut p = error.parts;
            p.episode = issued;
            let repaired = state(p);
            if kind == Subscribe {
                assert_eq!(
                    repaired
                        .live_start()
                        .map(|a| repaired.is_attempt_required(a)),
                    Some(true)
                );
            } else {
                assert!(repaired.has_stop_debt());
            }
        }
    }

    // Relax one rule at a time. Each refusal returns the entire next input.
    let refuse = |p, reason| {
        assert_eq!(SubscriptionState::validate_parts(&p), Err(reason));
        let error =
            SubscriptionState::from_parts(p).expect_err("invalid state parts must be refused");
        assert_eq!(error.refusal, reason);
        error.parts
    };
    let plan = |kind, ep, id, seq| {
        let mut p = base(10, ep, id, HolderTable::new());
        p.sequence = seq;
        state(p).plan_attempt(kind, TIMING, ExpiryWindow::unbounded())
    };
    let mut p = SubscriptionState::new(10).into_parts();
    p.current_start = plan(Unsubscribe, 1, 2, 2);
    p.active_stop = plan(Subscribe, 1, 2, 2);
    p.peer_sequence = Some(3);
    p = refuse(p, StartSlotKind);
    p.current_start = plan(Subscribe, 1, 2, 2);
    p = refuse(p, StopSlotKind);
    p.active_stop = plan(Unsubscribe, 1, 2, 2);
    p = refuse(p, StartSlotEpisode);
    p.current_start = plan(Subscribe, 0, 2, 2);
    p = refuse(p, StopSlotEpisode);
    p.active_stop = plan(Unsubscribe, 0, 2, 2);
    p = refuse(p, StartWithoutPeerDemand);
    p.holders = table(&[SubscriberHolder {
        uses_peer: false,
        ..peer
    }]);
    p = refuse(p, StartWithoutPeerDemand);
    p.holders = table(&[peer]);
    p = refuse(p, StartSlotAttemptId);
    p.current_start = plan(Subscribe, 0, 1, 2);
    p.next_attempt_id = 2;
    p = refuse(p, StopSlotAttemptId);
    p.active_stop = plan(Unsubscribe, 0, 1, 2);
    p = refuse(p, DuplicateAttemptId);
    p.current_start = plan(Subscribe, 0, 0, 2);
    p = refuse(p, StartSlotSequence);
    p.current_start = plan(Subscribe, 0, 0, 1);
    p.sequence = 2;
    p = refuse(p, StopSlotSequence);
    p.active_stop = plan(Unsubscribe, 0, 1, 1);
    p = refuse(p, DuplicateSequence);
    p.active_stop = plan(Unsubscribe, 0, 1, 0);
    p = refuse(p, PeerSequenceAhead);
    p.peer_sequence = Some(1);
    let mut s = state(p);
    s.fire_timer(RelayVersion::V4, 0);
    s.age(310);
    s.fire_timer(RelayVersion::V4, 0);
    s.queue_retry(0);
    assert_eq!(
        s.current_start().map(RemoteAttempt::phase),
        Some(AttemptPhase::Queued)
    );
    assert_eq!(
        s.active_stop().map(RemoteAttempt::phase),
        Some(AttemptPhase::Live)
    );
    let mut p = s.into_parts();
    p.current_start = None;
    p.holders = HolderTable::new();
    assert!(state(p).active_stop().is_some());
}

#[test]
fn backward_tick_checks_the_residual_lease_at_the_effective_time() {
    let expired = holder(1, true, TopicRelation::Active, window(Some(50), None));
    let mut s = state(base(100, 1, 0, table(&[expired])));
    let lease = window(Some(110), None);
    let effective_now = 40_u64.max(s.now_ms());
    assert!(!s.is_expiry_stop_due(V4_REMOTE, 40, lease.is_alive(40)));
    assert!(s.is_expiry_stop_due(V4_REMOTE, effective_now, lease.is_alive(effective_now)));
    s.age(effective_now);
    assert!(s.holders().is_empty());
}
