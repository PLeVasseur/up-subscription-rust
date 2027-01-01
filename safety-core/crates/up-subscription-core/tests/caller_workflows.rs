// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Contributors to the Eclipse uProtocol Project

//! Caller workflows: six downstream callers, kept as a permanent regression suite. Public imports
//! only. The API contract is in `api_contract.rs`.
use std::collections::HashMap;
use up_subscription_core::{
    AttemptTiming, AuthorityClass, ExpiryWindow, HolderTable, RelayError, RelayKind, RelayRequest,
    RelayVersion, RemoteAttempt, StateRefusal, StatusCodeError, SubscriberHolder,
    SubscriptionRelay, SubscriptionState, TableFull, TopicAddress, TopicError, TopicPolicy,
    TopicRelation, DEFAULT_RELAY_TTL_MS,
};

const POLICY: TopicPolicy = TopicPolicy {
    version: RelayVersion::V4,
    remote: true,
    indefinite: false,
};
const TIMING: AttemptTiming = AttemptTiming {
    timeout_ms: 300,
    rpc_deadline_ms: 500,
};

fn caller(caller_key: u64) -> SubscriberHolder {
    SubscriberHolder {
        client_id: 7,
        caller_key,
        uses_peer: true,
        remote_forwarding: false,
        status: TopicRelation::Pending,
        window: ExpiryWindow::unbounded(),
        last_sample_ms: None,
    }
}

fn request() -> RelayRequest {
    RelayRequest {
        version: RelayVersion::V4,
        kind: RelayKind::Subscribe,
        local_authority: AuthorityClass::Named,
        local_authority_key: 1,
        source_instance: 1,
        sink_instance: 2,
        topic: TopicAddress {
            authority: AuthorityClass::Named,
            authority_key: 2,
            service: 9,
            instance_id: 1,
            major: 1,
            resource: 0x8000,
        },
        window: ExpiryWindow::unbounded(),
        ttl_ms: u64::from(DEFAULT_RELAY_TTL_MS),
    }
}

/// 1. Normal use: join, plan and commit a Subscribe, relay it, then apply the answer.
#[test]
fn normal_use() -> Result<(), Box<dyn core::error::Error>> {
    let mut joined = HolderTable::<4>::new();
    joined.upsert(caller(1))?;
    let state = SubscriptionState::<4>::new(100);
    assert!(state.needs_remote_start(POLICY, &joined));

    let window = joined.aggregate_peer_demand(POLICY);
    let attempt = state.plan_attempt(RelayKind::Subscribe, TIMING, window);
    let mut parts = state.into_parts();
    parts.holders = joined;
    parts.current_start = attempt;
    parts.next_attempt_id += 1;
    parts.sequence += 1;
    let mut state = SubscriptionState::from_parts(parts)?;
    let relay = SubscriptionRelay::try_build(RelayRequest {
        window,
        ..request()
    })?;
    assert_eq!((relay.sink_resource(), relay.window()), (1, window));

    state.apply_fanout(TopicRelation::Active, window);
    assert_eq!(state.holders().read_status(1), TopicRelation::Active);
    assert!(!state.needs_remote_start(POLICY, state.holders()));
    Ok(())
}

/// 2. Refusal: the error names the repair, the move-only parts come back, the retry works.
#[test]
fn refusal_then_retry() -> Result<(), StateRefusal> {
    let mut parts = SubscriptionState::<2>::new(0).into_parts();
    assert!(parts.holders.upsert(caller(1)).is_ok());
    parts.current_start = SubscriptionState::<2>::new(0).plan_attempt(
        RelayKind::Unsubscribe,
        TIMING,
        ExpiryWindow::unbounded(),
    );
    parts.next_attempt_id = 1;
    parts.sequence = 1;
    // A borrowing check comes first for callers that want one.
    assert_eq!(
        SubscriptionState::validate_parts(&parts),
        Err(StateRefusal::StartSlotKind)
    );
    let state = SubscriptionState::from_parts(parts).or_else(|refused| {
        assert_eq!(refused.refusal, StateRefusal::StartSlotKind);
        let mut parts = refused.parts;
        assert_eq!(parts.holders.row(0), Some(caller(1)));
        parts.active_stop = parts.current_start.take();
        SubscriptionState::from_parts(parts).map_err(|again| again.refusal)
    })?;
    assert_eq!(state.holders().len(), 1);
    assert!(state.active_stop().is_some());

    // A stale snapshot mixed a call with a different episode. The returned
    // rows and call still belong to the original, authoritative episode.
    let mut p = SubscriptionState::<2>::new(0).into_parts();
    assert!(p.holders.upsert(caller(2)).is_ok());
    p.current_start = SubscriptionState::<2>::new(0).plan_attempt(
        RelayKind::Subscribe,
        TIMING,
        ExpiryWindow::unbounded(),
    );
    p.next_attempt_id = 1;
    p.sequence = 1;
    p.episode = 7;
    let restored = SubscriptionState::from_parts(p).or_else(|error| {
        assert_eq!(error.refusal, StateRefusal::StartSlotEpisode);
        let mut p = error.parts;
        p.episode = 0;
        SubscriptionState::from_parts(p).map_err(|again| again.refusal)
    })?;
    assert!(restored.live_start().is_some());
    assert_eq!(restored.holders().row(0), Some(caller(2)));

    let late = RelayRequest {
        ttl_ms: 0,
        ..request()
    };
    assert_eq!(SubscriptionRelay::try_build(late), Err(RelayError::ZeroTtl));
    assert!(SubscriptionRelay::try_build(request()).is_ok());
    Ok(())
}

/// 3. Another deployment: capacities other than the usual one, including zero.
#[test]
fn other_capacities() -> Result<(), TableFull> {
    fn fill<const H: usize>() -> Result<(), TableFull> {
        let mut table = HolderTable::<H>::new();
        for key in 0..H {
            if let Ok(key) = u64::try_from(key) {
                table.upsert(caller(key))?;
            }
        }
        assert_eq!(table.upsert(caller(u64::MAX)), Err(TableFull));
        assert_eq!(table.len(), H);
        Ok(())
    }
    fill::<0>()?;
    fill::<1>()?;
    fill::<7>()?;
    fill::<32>()
}

/// 4. Presence: an absent status is not a zero status, and only v3 defines a default.
#[test]
fn absent_is_not_zero() {
    let decode = TopicRelation::try_from_code;
    assert_eq!(decode(RelayVersion::V3, None), Ok(TopicRelation::Off));
    assert_eq!(decode(RelayVersion::V3, Some(0)), Ok(TopicRelation::Off));
    assert_eq!(
        decode(RelayVersion::V4, None),
        Err(StatusCodeError::Missing)
    );
    assert_eq!(
        decode(RelayVersion::V4, Some(0)),
        Err(StatusCodeError::Unknown)
    );
}

/// 5. Downstream composition: a service error that wraps this crate's errors, statuses
///    counted in a map, and a borrowed attempt returned from a helper.
#[test]
fn downstream_composition() -> Result<(), Box<dyn core::error::Error>> {
    fn in_flight<const H: usize>(state: &SubscriptionState<H>) -> Option<&RemoteAttempt> {
        state.live_start().or_else(|| state.active_stop())
    }
    fn relay_ttl(request: RelayRequest) -> Result<u32, Box<dyn core::error::Error>> {
        Ok(SubscriptionRelay::try_build(request)?.ttl_ms())
    }
    assert!(in_flight(&SubscriptionState::<1>::new(0)).is_none());

    let method_topic = TopicAddress {
        resource: 1,
        ..request().topic
    };
    let refused = relay_ttl(RelayRequest {
        topic: method_topic,
        ..request()
    });
    assert!(refused.is_err_and(|error| {
        let cause = error.source().and_then(|e| e.downcast_ref::<TopicError>());
        cause == Some(&TopicError::MethodResource)
    }));

    let mut p = SubscriptionState::<3>::new(0).into_parts();
    p.peer_sequence = Some(0);
    let result: Result<_, Box<dyn core::error::Error>> =
        SubscriptionState::from_parts(p).map_err(Into::into);
    assert!(result.is_err_and(|error| error
        .source()
        .and_then(|e| e.downcast_ref::<StateRefusal>())
        == Some(&StateRefusal::PeerSequenceAhead)));

    let mut table = HolderTable::<3>::new();
    table.upsert(caller(1))?;
    table.upsert(caller(2))?;
    let mut by_status: HashMap<TopicRelation, usize> = HashMap::new();
    for row in (0..3).filter_map(|index| table.row(index)) {
        *by_status.entry(row.status).or_default() += 1;
    }
    assert_eq!(by_status.get(&TopicRelation::Pending), Some(&2));
    Ok(())
}

/// 6. Wire binding: a relay alone, with the shell's authority table, gives the topic to
///    serialize, and one table key per name is all the core needs to refuse a loop.
#[test]
fn binding_reads_the_topic_from_the_relay() -> Result<(), RelayError> {
    const AUTHORITIES: [(&str, AuthorityClass); 3] = [
        ("", AuthorityClass::Local),
        ("vehicle-a", AuthorityClass::Named),
        ("vehicle-b", AuthorityClass::Named),
    ];
    fn authority(name: &str) -> Option<(AuthorityClass, u64)> {
        AUTHORITIES
            .iter()
            .enumerate()
            .find_map(|(key, &(host, class))| {
                let key = u64::try_from(key).ok()?;
                (name == host).then_some((class, key))
            })
    }
    fn render(relay: &SubscriptionRelay) -> String {
        let t = relay.topic();
        let host = usize::try_from(t.authority_key)
            .ok()
            .and_then(|key| AUTHORITIES.get(key))
            .map_or("?", |entry| entry.0);
        let (service, instance) = (t.service, t.instance_id);
        format!("//{host}/{service}.{instance}/{}/{:X}", t.major, t.resource)
    }
    let to = |local: &str, peer: &str, service, sink_instance| {
        let (local_authority, local_authority_key) =
            authority(local).ok_or(RelayError::SourceAuthority)?;
        let (authority, authority_key) = authority(peer).ok_or(RelayError::SinkAuthority)?;
        SubscriptionRelay::try_build(RelayRequest {
            local_authority,
            local_authority_key,
            sink_instance,
            topic: TopicAddress {
                authority,
                authority_key,
                service,
                ..request().topic
            },
            ..request()
        })
    };
    assert_eq!(
        to("unknown", "vehicle-b", 9, 2),
        Err(RelayError::SourceAuthority)
    );
    assert_eq!(to("vehicle-a", "", 9, 2), Err(RelayError::SinkAuthority));
    let nine = to("vehicle-a", "vehicle-b", 9, 2)?;
    let ten = to("vehicle-a", "vehicle-b", 10, 2)?;
    assert_eq!(render(&nine), "//vehicle-b/9.1/1/8000");
    assert_eq!(render(&ten), "//vehicle-b/10.1/1/8000");

    // The source instance is 1 throughout.
    let looped = to("vehicle-b", "vehicle-b", 9, 1);
    assert_eq!(looped, Err(RelayError::SharedInstance));
    assert!(to("vehicle-b", "vehicle-b", 9, 2).is_ok());
    assert!(to("vehicle-a", "vehicle-b", 9, 1).is_ok());
    Ok(())
}
