// SPDX-License-Identifier: Apache-2.0
//! QEMU smoke for up-subscription-core C3 (`QEMU_EMULATED_ONLY`): the unit scenarios and small
//! exhaustive sweeps of every module, run on the bare-metal image. Each `check` is one assertion.

use up_subscription_core::{
    is_valid_ttl, AttemptPhase, AttemptTiming, AuthorityClass, ExpiryWindow, HolderTable,
    RelayError, RelayKind, RelayRequest, RelayVersion, ResetCaller, ResetError, StateRefusal,
    StatusCodeError, StopDebt, SubscriberHolder, SubscriptionRelay, SubscriptionState, TableFull,
    TopicAddress, TopicCheckRequest, TopicError, TopicPolicy, TopicRelation, MAX_RELAY_TTL_MS,
    MAX_TIMESTAMP_MS, SERVICE_CALLER_TYPE,
};

type Check<'a> = &'a mut dyn FnMut(&'static str, bool);

const V4_REMOTE: TopicPolicy = TopicPolicy {
    version: RelayVersion::V4,
    remote: true,
    indefinite: false,
};
const TIMING: AttemptTiming = AttemptTiming {
    timeout_ms: 300,
    rpc_deadline_ms: 500,
};
const RELATIONS: [TopicRelation; 3] = [
    TopicRelation::Off,
    TopicRelation::Pending,
    TopicRelation::Active,
];
const VERSIONS: [RelayVersion; 2] = [RelayVersion::V3, RelayVersion::V4];
const INSTANTS: [Option<u64>; 5] = [None, Some(0), Some(999), Some(1000), Some(u64::MAX)];
const PERIODS: [Option<u32>; 4] = [None, Some(0), Some(10), Some(u32::MAX)];

fn window(expiry_ms: Option<u64>, period_ms: Option<u32>) -> ExpiryWindow {
    ExpiryWindow {
        expiry_ms,
        period_ms,
    }
}

fn holder(key: u64, uses_peer: bool, status: TopicRelation, w: ExpiryWindow) -> SubscriberHolder {
    SubscriberHolder {
        client_id: key as u32,
        caller_key: key,
        uses_peer,
        remote_forwarding: uses_peer,
        status,
        window: w,
        last_sample_ms: None,
    }
}

fn topic(authority: AuthorityClass, instance_id: u16, resource: u16) -> TopicAddress {
    TopicAddress {
        authority,
        authority_key: 2,
        service: 1,
        instance_id,
        major: 1,
        resource,
    }
}

fn request(version: RelayVersion, kind: RelayKind) -> RelayRequest {
    RelayRequest {
        version,
        kind,
        local_authority: AuthorityClass::Named,
        local_authority_key: 1,
        source_instance: 1,
        sink_instance: 2,
        topic: topic(AuthorityClass::Named, 1, 0x8000),
        window: window(Some(1_500), Some(5)),
        ttl_ms: 1_000,
    }
}

fn codes_round_trip(check: Check) {
    for v in VERSIONS {
        for r in RELATIONS {
            let c = r.code(v);
            check(
                "code decodes back",
                TopicRelation::from_code(v, Some(u64::from(c))) == Some(r),
            );
        }
        check(
            "code 4 is invalid",
            TopicRelation::from_code(v, Some(4)).is_none(),
        );
    }
    check(
        "v3 absent is off",
        TopicRelation::from_code(RelayVersion::V3, None) == Some(TopicRelation::Off),
    );
    check(
        "v4 absent is invalid",
        TopicRelation::from_code(RelayVersion::V4, None).is_none(),
    );
    check(
        "v4 zero is invalid",
        TopicRelation::from_code(RelayVersion::V4, Some(0)).is_none(),
    );
    let explain = TopicRelation::try_from_code;
    check(
        "v3 absent has a default",
        explain(RelayVersion::V3, None) == Ok(TopicRelation::Off),
    );
    check(
        "v4 absent is missing",
        explain(RelayVersion::V4, None) == Err(StatusCodeError::Missing),
    );
    check(
        "v4 zero is unknown",
        explain(RelayVersion::V4, Some(0)) == Err(StatusCodeError::Unknown),
    );
    check(
        "v4 active is 3",
        TopicRelation::Active.code(RelayVersion::V4) == 3,
    );
}

fn ttl_and_windows(check: Check) {
    check("ttl 0 invalid", !is_valid_ttl(0));
    check("ttl 1 valid", is_valid_ttl(1));
    check("ttl max valid", is_valid_ttl(MAX_RELAY_TTL_MS));
    check(
        "ttl max+1 invalid",
        !is_valid_ttl(MAX_RELAY_TTL_MS.wrapping_add(1)),
    );
    check(
        "stop admits any window",
        RelayKind::Unsubscribe.admits_window(window(Some(u64::MAX), None)),
    );
    check(
        "start admits max",
        RelayKind::Subscribe.admits_window(window(Some(MAX_TIMESTAMP_MS), None)),
    );
    check(
        "start refuses beyond max",
        !RelayKind::Subscribe.admits_window(window(Some(MAX_TIMESTAMP_MS.wrapping_add(1)), None)),
    );
    check(
        "cleared debt",
        StopDebt::cleared()
            == StopDebt {
                unresolved: false,
                pending_stop_count: 0,
                latest_confirmed: false,
            },
    );
}

fn window_sweep(check: Check) {
    for e in INSTANTS {
        for p in PERIODS {
            let a = window(e, p);
            check("window equals itself", a == a);
            check("unbounded covers all", ExpiryWindow::unbounded().covers(a));
            check("window covers itself", a.covers(a));
            for e2 in INSTANTS {
                for p2 in PERIODS {
                    let b = window(e2, p2);
                    let m = a.merge(b);
                    check("merge covers left", m.covers(a));
                    check("merge covers right", m.covers(b));
                    check("merge commutes", m == b.merge(a));
                }
            }
            check("alive at zero", a.is_alive(0));
            check(
                "expired past limit",
                !matches!(e, Some(x) if x < u64::MAX && a.is_alive(x.wrapping_add(1))),
            );
        }
    }
}

fn topics_and_relays(check: Check) {
    let ok = TopicCheckRequest {
        version: RelayVersion::V4,
        topic: topic(AuthorityClass::Named, 1, 0x8000),
    };
    check("v4 topic valid", ok.is_valid());
    let wild = TopicCheckRequest {
        version: RelayVersion::V4,
        topic: topic(AuthorityClass::Wildcard, 1, 0x8000),
    };
    check("v4 wildcard authority invalid", !wild.is_valid());
    check(
        "topic reasons",
        ok.validate() == Ok(()) && wild.validate() == Err(TopicError::WildcardAuthority),
    );
    let low = TopicCheckRequest {
        version: RelayVersion::V3,
        topic: topic(AuthorityClass::Named, 1, 0x7fff),
    };
    check(
        "v3 low resource invalid",
        !low.is_valid() && low.validate() == Err(TopicError::MethodResource),
    );
    for v in VERSIONS {
        for k in [RelayKind::Subscribe, RelayKind::Unsubscribe] {
            match SubscriptionRelay::build(request(v, k)) {
                None => check("valid relay builds", false),
                Some(r) => {
                    check("relay version", r.version() == v && r.kind() == k);
                    check(
                        "relay endpoints",
                        r.source_instance() == 1 && r.sink_instance() == 2,
                    );
                    check("relay topic", r.topic() == request(v, k).topic);
                    check("relay major", r.major_version() == v.major());
                    check("relay method", r.sink_resource() == k.method_resource());
                    check("relay ttl", r.ttl_ms() == 1_000);
                    let carried = if k == RelayKind::Subscribe {
                        window(Some(1_500), Some(5))
                    } else {
                        ExpiryWindow::unbounded()
                    };
                    check("relay payload window", r.window() == carried);
                }
            }
        }
    }
    let r = request(RelayVersion::V4, RelayKind::Subscribe);
    check(
        "same endpoint refused",
        SubscriptionRelay::build(RelayRequest {
            local_authority_key: 2,
            sink_instance: 1,
            ..r
        })
        .is_none(),
    );
    check(
        "other authority admitted",
        SubscriptionRelay::build(RelayRequest {
            sink_instance: 1,
            ..r
        })
        .is_some(),
    );
    let served = |service| {
        SubscriptionRelay::build(RelayRequest {
            topic: TopicAddress { service, ..r.topic },
            ..r
        })
        .map(|x| x.topic())
    };
    check(
        "topics stay distinct",
        served(9).is_some() && served(10).is_some() && served(9) != served(10),
    );
    check(
        "local source refused",
        SubscriptionRelay::build(RelayRequest {
            local_authority: AuthorityClass::Local,
            ..r
        })
        .is_none(),
    );
    check(
        "zero ttl refused",
        SubscriptionRelay::build(RelayRequest { ttl_ms: 0, ..r }).is_none(),
    );
    check(
        "wildcard sink refused",
        SubscriptionRelay::build(RelayRequest {
            sink_instance: 0xffff,
            ..r
        })
        .is_none(),
    );
    let reason = |r| SubscriptionRelay::try_build(r).err();
    check("reason valid", reason(r).is_none());
    check(
        "reason source authority",
        reason(RelayRequest {
            local_authority: AuthorityClass::Local,
            ..r
        }) == Some(RelayError::SourceAuthority),
    );
    check(
        "reason source instance",
        reason(RelayRequest {
            source_instance: 0,
            ..r
        }) == Some(RelayError::SourceInstance),
    );
    check(
        "reason sink authority",
        reason(RelayRequest {
            topic: topic(AuthorityClass::Local, 1, 0x8000),
            ..r
        }) == Some(RelayError::SinkAuthority),
    );
    check(
        "reason sink instance",
        reason(RelayRequest {
            sink_instance: 0xffff,
            ..r
        }) == Some(RelayError::SinkInstance),
    );
    check(
        "reason topic",
        reason(RelayRequest {
            topic: topic(AuthorityClass::Named, 0, 0x8000),
            ..r
        }) == Some(RelayError::Topic(TopicError::ZeroInstance)),
    );
    check(
        "reason shared instance",
        reason(RelayRequest {
            local_authority_key: 2,
            sink_instance: 1,
            ..r
        }) == Some(RelayError::SharedInstance),
    );
    check(
        "reason zero ttl",
        reason(RelayRequest { ttl_ms: 0, ..r }) == Some(RelayError::ZeroTtl),
    );
    check(
        "reason long ttl",
        reason(RelayRequest {
            ttl_ms: MAX_RELAY_TTL_MS + 1,
            ..r
        }) == Some(RelayError::TtlTooLong),
    );
    check(
        "reason late expiry",
        reason(RelayRequest {
            window: window(Some(u64::MAX), None),
            ..r
        }) == Some(RelayError::ExpirationTooLate),
    );
    check(
        "late expiry refused",
        SubscriptionRelay::build(RelayRequest {
            window: window(Some(u64::MAX), None),
            ..r
        })
        .is_none(),
    );
}

fn fill<const H: usize>(check: Check) {
    let mut t: HolderTable<H> = HolderTable::new();
    check(
        "fresh table empty",
        t.is_empty() && t.len() == 0 && t.row(0).is_none(),
    );
    let mut key = 1u64;
    while key <= H as u64 {
        check(
            "join fits",
            t.upsert(holder(
                key,
                key % 2 == 1,
                TopicRelation::Active,
                window(Some(100 + key), Some(10)),
            ))
            .is_ok(),
        );
        key += 1;
    }
    check("filled to capacity", t.len() == H);
    check(
        "newcomer refused",
        t.upsert(holder(99, true, TopicRelation::Active, window(None, None))) == Err(TableFull),
    );
    check(
        "refusal leaves table",
        t.len() == H && t.read_status(99) == TopicRelation::Off,
    );
    if H > 0 {
        check(
            "renewal fits",
            t.upsert(holder(
                1,
                true,
                TopicRelation::Pending,
                window(Some(7), None),
            ))
            .is_ok(),
        );
        check(
            "renewal first",
            matches!(t.row(0), Some(h) if h.caller_key == 1),
        );
        check("renewed status", t.read_status(1) == TopicRelation::Pending);
        check(
            "remove returns row",
            t.remove(1).is_some() && t.remove(1).is_none(),
        );
        check("removed one", t.len() == H - 1);
    }
    t.expire(103);
    let mut i = 0;
    while i < H {
        check(
            "expire keeps alive rows",
            !matches!(t.row(i), Some(h) if !h.window.is_alive(103)),
        );
        i += 1;
    }
    t.set_peer_status(TopicRelation::Off);
    let mut i = 0;
    while i < H {
        check(
            "set peer status",
            !matches!(t.row(i), Some(h) if h.uses_peer && h.status != TopicRelation::Off),
        );
        i += 1;
    }
}

fn table_queries(check: Check) {
    let w = window(Some(50), Some(10));
    let a = holder(1, true, TopicRelation::Active, w);
    let b = holder(2, false, TopicRelation::Active, window(Some(500), None));
    let mut t: HolderTable<4> = HolderTable::default();
    check("join b", t.upsert(b).is_ok());
    check("join a", t.upsert(a).is_ok());
    check(
        "order a b",
        matches!(t.row(0), Some(h) if h == a) && matches!(t.row(1), Some(h) if h == b),
    );
    check("peer demand", t.has_peer_demand());
    check(
        "alive at 500",
        t.has_alive_holder(500) && !t.has_alive_holder(501),
    );
    check("aggregate", t.aggregate_peer_demand(V4_REMOTE) == w);
    check(
        "indefinite aggregate",
        t.aggregate_peer_demand(TopicPolicy {
            indefinite: true,
            ..V4_REMOTE
        }) == window(None, Some(10)),
    );
    check(
        "covers",
        t.covers_peer_demand(50, w) && !t.covers_peer_demand(51, w),
    );
    check(
        "narrow does not cover",
        !t.covers_peer_demand(0, window(Some(40), Some(10))),
    );
    let mut parts = SubscriptionState::<4>::new(0).into_parts();
    parts.holders = t;
    let Ok(s_both) = SubscriptionState::from_parts(parts) else {
        check("state from holders", false);
        return;
    };
    check("not last active", !s_both.is_leave_stop_due(V4_REMOTE, 1, false));
    check(
        "not last direct with lease",
        !s_both.is_leave_stop_due(V4_REMOTE, 2, true),
    );
    let mut parts = s_both.into_parts();
    let _ = parts.holders.remove(2);
    let Ok(s_peer) = SubscriptionState::from_parts(parts) else {
        check("state peer only", false);
        return;
    };
    check("last active owes stop", s_peer.is_leave_stop_due(V4_REMOTE, 1, false));
    let mut parts = s_peer.into_parts();
    let _ = parts.holders.remove(1);
    check("join direct b", parts.holders.upsert(b).is_ok());
    let Ok(s_direct) = SubscriptionState::from_parts(parts) else {
        check("state direct only", false);
        return;
    };
    check(
        "direct last alone no stop",
        !s_direct.is_leave_stop_due(V4_REMOTE, 2, false),
    );
    check(
        "direct last with live lease owes stop",
        s_direct.is_leave_stop_due(V4_REMOTE, 2, true),
    );
    if let Some(live_stop) =
        s_direct.plan_attempt(RelayKind::Unsubscribe, TIMING, ExpiryWindow::unbounded())
    {
        let mut parts = s_direct.into_parts();
        parts.active_stop = Some(live_stop);
        parts.next_attempt_id = 1;
        parts.sequence = 1;
        let Ok(s_open) = SubscriptionState::from_parts(parts) else {
            check("state open stop", false);
            return;
        };
        check(
            "open stop blocks direct release",
            !s_open.is_leave_stop_due(V4_REMOTE, 2, true),
        );
        let mut parts = s_open.into_parts();
        if let Some(stop) = parts.active_stop.as_mut() {
            stop.supersede();
        }
        let Ok(s_sup) = SubscriptionState::from_parts(parts) else {
            check("state superseded stop", false);
            return;
        };
        check(
            "superseded stop allows direct release",
            s_sup.is_leave_stop_due(V4_REMOTE, 2, true),
        );
    } else {
        check("plan direct stop", false);
    }
    check(
        "sample due first time",
        a.is_sample_due(RelayVersion::V4, 0),
    );
    let sampled = SubscriberHolder {
        last_sample_ms: Some(100),
        ..a
    };
    check(
        "sample paced",
        !sampled.is_sample_due(RelayVersion::V4, 105)
            && sampled.is_sample_due(RelayVersion::V4, 110),
    );
    check(
        "v3 ignores pacing",
        sampled.is_sample_due(RelayVersion::V3, 101),
    );
}

fn attempts(check: Check) {
    let s: SubscriptionState<4> = SubscriptionState::new(100);
    let Some(mut a) = s.plan_attempt(RelayKind::Subscribe, TIMING, window(Some(9_000), Some(50)))
    else {
        check("allocates", false);
        return;
    };
    check(
        "deadlines",
        a.due_ms() == 400 && a.rpc_due_ms() == 600 && a.phase() == AttemptPhase::Live,
    );
    check(
        "ids",
        a.attempt_id() == 0
            && a.episode() == 0
            && a.sequence() == 0
            && a.kind() == RelayKind::Subscribe,
    );
    check("window kept", a.window() == window(Some(9_000), Some(50)));
    a.time_out(RelayVersion::V3, 400, 0);
    check("v3 timer strict", a.phase() == AttemptPhase::Live);
    a.time_out(RelayVersion::V4, 400, 0);
    check("v4 timer inclusive", a.phase() == AttemptPhase::TimedOut);
    a.queue(1);
    check(
        "queue other id ignored",
        a.phase() == AttemptPhase::TimedOut,
    );
    a.queue(0);
    check("queued", a.phase() == AttemptPhase::Queued);
    a.supersede();
    check("start not superseded", a.phase() == AttemptPhase::Queued);
    let Some(mut stop) = s.plan_attempt(RelayKind::Unsubscribe, TIMING, ExpiryWindow::unbounded())
    else {
        check("allocates stop", false);
        return;
    };
    stop.supersede();
    check(
        "live stop superseded",
        stop.phase() == AttemptPhase::Superseded,
    );
    let edge: SubscriptionState<4> = SubscriptionState::new(u64::MAX - 400);
    check(
        "deadline overflow refused",
        edge.plan_attempt(RelayKind::Subscribe, TIMING, ExpiryWindow::unbounded())
            .is_none(),
    );
}

fn state_transitions(check: Check) {
    let s: SubscriptionState<4> = SubscriptionState::new(10);
    check(
        "new state",
        s.now_ms() == 10 && s.holders().is_empty() && s.remote_status() == TopicRelation::Off,
    );
    check("no debt", !s.has_stop_debt() && s.live_start().is_none());
    let mut incoming: HolderTable<4> = HolderTable::new();
    check(
        "join",
        incoming
            .upsert(holder(
                1,
                true,
                TopicRelation::Pending,
                window(Some(1_000), None),
            ))
            .is_ok(),
    );
    check("needs start", s.needs_remote_start(V4_REMOTE, &incoming));
    let mut parts = s.into_parts();
    parts.holders = incoming;
    parts.next_attempt_id = 1;
    parts.sequence = 1;
    parts.current_start = SubscriptionState::<4>::new(10).plan_attempt(
        RelayKind::Unsubscribe,
        TIMING,
        ExpiryWindow::unbounded(),
    );
    check(
        "borrowing check",
        SubscriptionState::validate_parts(&parts) == Err(StateRefusal::StartSlotKind),
    );
    let Err(refused) = SubscriptionState::from_parts(parts) else {
        check("misplaced stop refused", false);
        return;
    };
    check(
        "refusal keeps the table",
        refused.parts.holders.read_status(1) == TopicRelation::Pending
            && refused.parts.holders.len() == 1,
    );
    check(
        "refusal names the slot",
        refused.refusal == StateRefusal::StartSlotKind,
    );
    let mut parts = refused.parts;
    check(
        "refusal keeps the attempt",
        parts.current_start.take().is_some(),
    );
    // One preview from episode zero. The returned state must be the original
    // input, including the call and the peer holder, on every refusal.
    let start = || {
        SubscriptionState::<4>::new(10).plan_attempt(
            RelayKind::Subscribe,
            TIMING,
            ExpiryWindow::unbounded(),
        )
    };
    let stop = || {
        SubscriptionState::<4>::new(10).plan_attempt(
            RelayKind::Unsubscribe,
            TIMING,
            ExpiryWindow::unbounded(),
        )
    };
    parts.current_start = start();
    parts.episode = 7;
    let Err(stale) = SubscriptionState::from_parts(parts) else {
        check("stale start refused", false);
        return;
    };
    check(
        "stale start episode",
        stale.refusal == StateRefusal::StartSlotEpisode,
    );
    let mut parts = stale.parts;
    check(
        "stale start custody",
        parts.current_start == start()
            && parts.episode == 7
            && parts.next_attempt_id == 1
            && parts.sequence == 1
            && parts.holders.row(0)
                == Some(holder(
                    1,
                    true,
                    TopicRelation::Pending,
                    window(Some(1_000), None),
                ))
            && parts.holders.len() == 1,
    );
    parts.current_start = None;
    parts.active_stop = stop();
    check(
        "stale stop episode",
        SubscriptionState::validate_parts(&parts) == Err(StateRefusal::StopSlotEpisode),
    );
    parts.episode = 0;
    parts.current_start = start();
    check(
        "duplicate wire ID",
        SubscriptionState::validate_parts(&parts) == Err(StateRefusal::DuplicateAttemptId),
    );
    parts.active_stop = None;
    parts.next_attempt_id = 0;
    check(
        "start ID bound",
        SubscriptionState::validate_parts(&parts) == Err(StateRefusal::StartSlotAttemptId),
    );
    parts.next_attempt_id = 1;
    parts.sequence = 0;
    check(
        "start sequence bound",
        SubscriptionState::validate_parts(&parts) == Err(StateRefusal::StartSlotSequence),
    );
    parts.sequence = 1;
    parts.peer_sequence = Some(1);
    check(
        "peer sequence bound",
        SubscriptionState::validate_parts(&parts) == Err(StateRefusal::PeerSequenceAhead),
    );
    parts.peer_sequence = None;
    let saved = core::mem::take(&mut parts.holders);
    check(
        "no peer demand",
        SubscriptionState::validate_parts(&parts) == Err(StateRefusal::StartWithoutPeerDemand),
    );
    parts.holders = saved;
    let Ok(mut s2) = SubscriptionState::from_parts(parts) else {
        check("from parts", false);
        return;
    };
    check(
        "same episode start is live",
        s2.live_start().is_some_and(|a| s2.is_attempt_required(a)),
    );
    s2.apply_fanout(TopicRelation::Active, window(Some(1_000), None));
    check(
        "fanout active",
        s2.remote_status() == TopicRelation::Active && s2.established().is_some(),
    );
    check(
        "fanout sets peers",
        s2.holders().read_status(1) == TopicRelation::Active,
    );
    check(
        "covered after grant",
        !s2.needs_remote_start(V4_REMOTE, s2.holders()),
    );
    s2.age(5);
    check(
        "clock never runs back",
        s2.now_ms() == 10 && s2.holders().len() == 1,
    );
    check(
        "expiry stop owed before ageing",
        s2.is_expiry_stop_due(V4_REMOTE, 2_000, true),
    );
    s2.age(2_000);
    check(
        "aged out",
        s2.holders().is_empty() && s2.established().is_none() && s2.now_ms() == 2_000,
    );
    check(
        "expiry stop not owed when empty",
        !s2.is_expiry_stop_due(V4_REMOTE, 2_000, true),
    );
    s2.fire_timer(RelayVersion::V4, 0);
    s2.queue_retry(0);
    check(
        "denied reset",
        s2.reset(ResetCaller::from_caller_type(1)) == Err(ResetError::PermissionDenied),
    );
    check(
        "service reset",
        s2.reset(ResetCaller::from_caller_type(SERVICE_CALLER_TYPE))
            .is_ok(),
    );
    check(
        "episode advanced",
        s2.episode() == 1 && s2.remote_status() == TopicRelation::Off,
    );
    check(
        "counters kept",
        s2.next_attempt_id() == 1 && s2.sequence() == 1 && s2.peer_sequence().is_none(),
    );
    check(
        "cleared",
        !s2.failed() && !s2.remote_pending() && s2.next_stop_cmd() == 0,
    );
    check(
        "slots cleared",
        s2.current_start().is_none() && s2.active_stop().is_none(),
    );
    check(
        "debt cleared",
        s2.stop_debt() == StopDebt::cleared() && s2.promised() == ExpiryWindow::unbounded(),
    );
}

pub fn up_smoke(check: &mut dyn FnMut(&'static str, bool)) {
    codes_round_trip(check);
    ttl_and_windows(check);
    window_sweep(check);
    topics_and_relays(check);
    fill::<0>(check);
    fill::<1>(check);
    fill::<2>(check);
    fill::<4>(check);
    fill::<7>(check);
    table_queries(check);
    attempts(check);
    state_transitions(check);
}
