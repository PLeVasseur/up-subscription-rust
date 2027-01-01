// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Contributors to the Eclipse uProtocol Project

//! What callers may rely on: traits, sizes, custody and refusals. Most checks here are
//! compile errors, so `cargo test --no-run` finds them.
//!
//! The crate stores no credential and writes no caller buffer, so the redaction and
//! untouched-buffer checks of the crate starter have nothing to test here.
use core::error::Error;
use core::fmt::{Debug, Display};
use core::hash::Hash;
use core::mem::size_of;
use up_subscription_core::{
    AttemptPhase, AttemptTiming, AuthorityClass, ExpiryWindow, HolderTable, RelayError, RelayKind,
    RelayRequest, RelayVersion, RemoteAttempt, ResetCaller, ResetError, StateParts,
    StatePartsError, StateRefusal, StatusCodeError, StopDebt, SubscriberHolder, SubscriptionRelay,
    SubscriptionState, TableFull, TopicAddress, TopicCheckRequest, TopicError, TopicPolicy,
    TopicRelation, MAX_RELAY_TTL_MS, MAX_TIMESTAMP_MS,
};

/// Fails to compile unless each type meets every listed bound.
macro_rules! assert_impl {
    ($($ty:ty),+ $(,)? => $($bound:tt)+) => {
        const _: () = {
            const fn check<T: $($bound)+>() {}
            $(check::<$ty>();)+
        };
    };
}

/// Fails to compile (E0283 or E0790) if a type implements the trait: two blanket impls
/// then apply and `_` is ambiguous.
macro_rules! assert_not_impl {
    ($($ty:ty),+ $(,)? => $bound:path) => {
        $(const _: () = {
            trait Ambiguous<Tag> {
                fn check() {}
            }
            struct Implemented;
            impl<T: ?Sized> Ambiguous<()> for T {}
            impl<T: ?Sized + $bound> Ambiguous<Implemented> for T {}
            let _ = <$ty as Ambiguous<_>>::check;
        };)+
    };
}

/// Fails to compile unless each type is `Copy` and no larger than the budget.
macro_rules! assert_small_copy {
    ($($ty:ty),+ $(,)? => $max_bytes:expr) => {
        const _: () = {
            const fn check<T: Copy>() {
                assert!(size_of::<T>() <= $max_bytes);
            }
            $(check::<$ty>();)+
        };
    };
}

// Every public type (26).
assert_impl!(
    ExpiryWindow, StopDebt, HolderTable<4>, SubscriberHolder, TableFull, AuthorityClass,
    RelayError, RelayKind, RelayRequest, RelayVersion, StatusCodeError, SubscriptionRelay,
    TopicAddress, TopicCheckRequest, TopicError, TopicPolicy, TopicRelation, AttemptPhase,
    AttemptTiming, RemoteAttempt, ResetCaller, ResetError, StateParts<4>, StatePartsError<4>,
    StateRefusal, SubscriptionState<4>
    => Send + Sync + Debug + PartialEq + Eq
);
assert_impl!(
    TableFull, RelayError, StatusCodeError, TopicError, ResetError, StateRefusal,
    StatePartsError<4>
    => Display + Error
);
assert_impl!(
    AuthorityClass, RelayKind, RelayVersion, TopicRelation, AttemptPhase, ResetCaller,
    TopicAddress
    => Hash
);

// `Copy` is a decision with a 64-byte budget.
assert_small_copy!(
    ExpiryWindow, StopDebt, SubscriberHolder, TableFull, AuthorityClass, RelayError, RelayKind,
    RelayRequest, RelayVersion, StatusCodeError, TopicAddress, TopicCheckRequest, TopicError,
    TopicPolicy, TopicRelation, AttemptPhase, AttemptTiming, ResetCaller, ResetError, StateRefusal
    => 64
);

// Everything over the budget, and everything that owns state, moves.
assert_not_impl!(
    HolderTable<0>, HolderTable<4>, SubscriptionRelay, RemoteAttempt, StateParts<4>,
    StatePartsError<4>, SubscriptionState<4>
    => Copy
);
assert_not_impl!(
    HolderTable<0>, HolderTable<4>, SubscriptionRelay, RemoteAttempt, StateParts<4>,
    StatePartsError<4>, SubscriptionState<4>
    => Clone
);

// Exact signatures: a refused rebuild hands the parts back, and an attempt view borrows
// its state.
const _: () = assert!(size_of::<StateRefusal>() == 1);
const _: fn(StateParts<4>) -> Result<SubscriptionState<4>, StatePartsError<4>> =
    SubscriptionState::from_parts;
const _: fn(&StateParts<4>) -> Result<(), StateRefusal> = SubscriptionState::validate_parts;
const _: fn(RelayRequest) -> Result<SubscriptionRelay, RelayError> = SubscriptionRelay::try_build;
const _: fn(&SubscriptionRelay) -> TopicAddress = SubscriptionRelay::topic;
const _: for<'a> fn(&'a SubscriptionState<4>) -> Option<&'a RemoteAttempt> =
    SubscriptionState::live_start;
const _: fn(&SubscriptionState<4>, TopicPolicy, u64, bool) -> bool =
    SubscriptionState::is_leave_stop_due;

const TIMING: AttemptTiming = AttemptTiming {
    timeout_ms: 300,
    rpc_deadline_ms: 500,
};

fn holder(caller_key: u64) -> SubscriberHolder {
    SubscriberHolder {
        client_id: 7,
        caller_key,
        uses_peer: true,
        remote_forwarding: true,
        status: TopicRelation::Active,
        window: ExpiryWindow::unbounded(),
        last_sample_ms: None,
    }
}

fn table<const H: usize>(keys: &[u64]) -> HolderTable<H> {
    let mut table = HolderTable::new();
    for key in keys {
        assert_eq!(table.upsert(holder(*key)), Ok(()));
    }
    table
}

fn planned(
    episode: u64,
    id: u64,
    seq: u64,
    kind: RelayKind,
    window: ExpiryWindow,
) -> Option<RemoteAttempt> {
    let mut p = SubscriptionState::<0>::new(100).into_parts();
    p.episode = episode;
    p.next_attempt_id = id;
    p.sequence = seq;
    let state = SubscriptionState::from_parts(p).ok()?;
    state.plan_attempt(kind, TIMING, window)
}

/// Two holders and two distinct calls. Each refusal fixture changes one property.
fn parts<const H: usize>(episode: u64) -> StateParts<H> {
    let window = ExpiryWindow {
        expiry_ms: Some(9_000),
        period_ms: Some(50),
    };
    let current_start = planned(episode, 1, 4, RelayKind::Subscribe, window);
    let active_stop = planned(
        episode,
        2,
        5,
        RelayKind::Unsubscribe,
        ExpiryWindow::unbounded(),
    );
    assert!(current_start.is_some() && active_stop.is_some());
    StateParts {
        now_ms: 101,
        holders: table(&[1, 2]),
        remote_status: TopicRelation::Pending,
        established: Some(window),
        promised: window,
        episode,
        next_attempt_id: 3,
        current_start,
        active_stop,
        stop_debt: StopDebt {
            unresolved: true,
            pending_stop_count: 4,
            latest_confirmed: true,
        },
        next_stop_cmd: 5,
        failed: true,
        remote_pending: true,
        sequence: 6,
        peer_sequence: Some(5),
    }
}

#[test]
fn refused_parts_come_back_unchanged() {
    use StateRefusal::*;
    fn at<const H: usize>() {
        type Edit<const H: usize> = fn(&mut StateParts<H>);
        let cases: [(StateRefusal, Edit<H>); 12] = [
            (StartSlotKind, |p| p.current_start = p.active_stop.take()),
            (StopSlotKind, |p| p.active_stop = p.current_start.take()),
            (StartSlotEpisode, |p| {
                p.current_start = planned(1, 1, 4, RelayKind::Subscribe, p.promised)
            }),
            (StopSlotEpisode, |p| {
                p.active_stop = planned(3, 2, 5, RelayKind::Unsubscribe, p.promised)
            }),
            (StartWithoutPeerDemand, |p| {
                p.holders = HolderTable::new();
                assert!(p
                    .holders
                    .upsert(SubscriberHolder {
                        uses_peer: false,
                        ..holder(2)
                    })
                    .is_ok());
            }),
            (StartSlotAttemptId, |p| {
                p.current_start = planned(2, 3, 4, RelayKind::Subscribe, p.promised)
            }),
            (StopSlotAttemptId, |p| p.next_attempt_id = 2),
            (DuplicateAttemptId, |p| {
                p.active_stop = planned(2, 1, 5, RelayKind::Unsubscribe, p.promised)
            }),
            (StartSlotSequence, |p| {
                p.current_start = planned(2, 1, 6, RelayKind::Subscribe, p.promised)
            }),
            (StopSlotSequence, |p| {
                p.active_stop = planned(2, 2, 6, RelayKind::Unsubscribe, p.promised)
            }),
            (DuplicateSequence, |p| {
                p.active_stop = planned(2, 2, 4, RelayKind::Unsubscribe, p.promised)
            }),
            (PeerSequenceAhead, |p| p.peer_sequence = Some(6)),
        ];
        for (refusal, edit) in cases {
            let bad = || {
                let mut p = parts::<H>(2);
                edit(&mut p);
                p
            };
            let result = SubscriptionState::from_parts(bad());
            assert_eq!(
                result,
                Err(StatePartsError {
                    refusal,
                    parts: bad()
                })
            );
            if let Err(error) = result {
                assert_eq!(
                    SubscriptionState::validate_parts(&error.parts),
                    Err(refusal)
                );
                assert_eq!(
                    error
                        .source()
                        .and_then(|e| e.downcast_ref::<StateRefusal>()),
                    Some(&refusal)
                );
                for i in 0..H {
                    assert_eq!(error.parts.holders.row(i), bad().holders.row(i));
                }
            }
        }
        assert_eq!(
            SubscriptionState::from_parts(parts::<H>(2)).map(SubscriptionState::into_parts),
            Ok(parts::<H>(2))
        );
    }
    at::<2>();
    at::<4>();
    at::<9>();
}

#[test]
fn refused_transitions_leave_the_owner_unchanged() {
    let mut full = table::<2>(&[1, 2]);
    assert_eq!(full.upsert(holder(3)), Err(TableFull));
    assert_eq!(full, table(&[1, 2]));

    let fresh = |episode| SubscriptionState::from_parts(parts::<4>(episode)).ok();
    for (episode, caller, error) in [
        (2, ResetCaller::Other, ResetError::PermissionDenied),
        (u64::MAX, ResetCaller::Service, ResetError::EpisodeExhausted),
    ] {
        let mut state = fresh(episode);
        if let Some(state) = &mut state {
            assert_eq!(state.reset(caller), Err(error));
        }
        assert!(state.is_some());
        assert_eq!(state, fresh(episode));
    }
}

#[test]
fn table_equality_ignores_cells_left_empty() {
    let mut gap = table::<3>(&[1, 2, 3]);
    assert!(gap.remove(2).is_some());
    assert_eq!(gap, table(&[1, 3]));
    assert_ne!(gap, table(&[3, 1]));
    assert_ne!(gap, table(&[1, 2, 3]));
}

/// A request that `try_build` accepts for either generation and kind.
fn request(version: RelayVersion, kind: RelayKind) -> RelayRequest {
    RelayRequest {
        version,
        kind,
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
        ttl_ms: 1_000,
    }
}

#[test]
fn relay_refusals_are_told_apart() {
    let ok = request(RelayVersion::V4, RelayKind::Subscribe);
    let late = ExpiryWindow {
        expiry_ms: Some(MAX_TIMESTAMP_MS + 1),
        period_ms: None,
    };
    type Edit = fn(&mut RelayRequest);
    let edits: [(Edit, RelayError); 11] = [
        (
            |r| r.local_authority = AuthorityClass::Local,
            RelayError::SourceAuthority,
        ),
        (|r| r.source_instance = 0, RelayError::SourceInstance),
        (|r| r.source_instance = 0xFFFF, RelayError::SourceInstance),
        (
            |r| r.topic.authority = AuthorityClass::Wildcard,
            RelayError::SinkAuthority,
        ),
        (|r| r.sink_instance = 0, RelayError::SinkInstance),
        (|r| r.sink_instance = 0xFFFF, RelayError::SinkInstance),
        (
            |r| r.topic.resource = 1,
            RelayError::Topic(TopicError::MethodResource),
        ),
        (
            |r| (r.local_authority_key, r.sink_instance) = (2, 1),
            RelayError::SharedInstance,
        ),
        (|r| r.ttl_ms = 0, RelayError::ZeroTtl),
        (|r| r.ttl_ms = MAX_RELAY_TTL_MS + 1, RelayError::TtlTooLong),
        (
            |r| r.window.expiry_ms = Some(MAX_TIMESTAMP_MS + 1),
            RelayError::ExpirationTooLate,
        ),
    ];
    for (edit, error) in edits {
        let mut bad = ok;
        edit(&mut bad);
        assert_eq!(SubscriptionRelay::try_build(bad), Err(error));
        assert!(SubscriptionRelay::build(bad).is_none());
    }
    // An Unsubscribe carries no options, so a late expiration does not refuse it.
    for version in [RelayVersion::V3, RelayVersion::V4] {
        let stop = RelayRequest {
            window: late,
            ..request(version, RelayKind::Unsubscribe)
        };
        assert_eq!(
            SubscriptionRelay::try_build(stop).ok(),
            SubscriptionRelay::build(stop)
        );
        assert!(SubscriptionRelay::build(stop).is_some());
    }
}

/// Exercise adjacent checks together. TTL zero also fails the general TTL predicate.
/// Zero and an overlong TTL cannot coexist, so test both against late expiry.
#[test]
fn adjacent_relay_refusals_keep_the_documented_order() {
    use RelayError::*;
    type Edit = fn(&mut RelayRequest);
    let pairs: [(Edit, RelayError); 10] = [
        (
            |r| {
                r.local_authority = AuthorityClass::Local;
                r.source_instance = 0;
            },
            SourceAuthority,
        ),
        (
            |r| {
                r.source_instance = 0;
                r.topic.authority = AuthorityClass::Wildcard;
            },
            SourceInstance,
        ),
        (
            |r| {
                r.topic.authority = AuthorityClass::Wildcard;
                r.sink_instance = 0;
            },
            SinkAuthority,
        ),
        (
            |r| {
                r.sink_instance = 0;
                r.topic.resource = 1;
            },
            SinkInstance,
        ),
        (
            |r| {
                r.topic.resource = 1;
                r.local_authority_key = r.topic.authority_key;
                r.sink_instance = r.source_instance;
            },
            Topic(TopicError::MethodResource),
        ),
        (
            |r| {
                r.local_authority_key = r.topic.authority_key;
                r.sink_instance = r.source_instance;
                r.ttl_ms = 0;
            },
            SharedInstance,
        ),
        (
            |r| {
                r.local_authority_key = r.topic.authority_key;
                r.sink_instance = r.source_instance;
                r.ttl_ms = MAX_RELAY_TTL_MS + 1;
            },
            SharedInstance,
        ),
        (|r| r.ttl_ms = 0, ZeroTtl),
        (
            |r| {
                r.ttl_ms = 0;
                r.window.expiry_ms = Some(MAX_TIMESTAMP_MS + 1);
            },
            ZeroTtl,
        ),
        (
            |r| {
                r.ttl_ms = MAX_RELAY_TTL_MS + 1;
                r.window.expiry_ms = Some(MAX_TIMESTAMP_MS + 1);
            },
            TtlTooLong,
        ),
    ];
    for version in [RelayVersion::V3, RelayVersion::V4] {
        for (edit, first) in pairs {
            let mut r = request(version, RelayKind::Subscribe);
            edit(&mut r);
            assert_eq!(SubscriptionRelay::try_build(r), Err(first));
            assert!(SubscriptionRelay::build(r).is_none());
        }
    }
}

/// An accepted relay keeps the whole topic: changing any one field changes `topic()`.
#[test]
fn relay_keeps_every_topic_field() -> Result<(), RelayError> {
    type Edit = fn(&mut TopicAddress);
    let edits: [Edit; 6] = [
        |_| {},
        |t| t.authority_key = 3,
        |t| t.service = 10,
        |t| t.instance_id = 2,
        |t| t.major = 2,
        |t| t.resource = 0x8001,
    ];
    for version in [RelayVersion::V3, RelayVersion::V4] {
        for kind in [RelayKind::Subscribe, RelayKind::Unsubscribe] {
            let mut seen = Vec::new();
            for edit in edits {
                let mut asked = request(version, kind);
                edit(&mut asked.topic);
                let relay = SubscriptionRelay::try_build(asked)?;
                assert_eq!(relay.topic(), asked.topic);
                assert!(!seen.contains(&relay), "two topics give one relay");
                seen.push(relay);
            }
        }
    }
    Ok(())
}

/// The core compares the authorities itself. One endpoint is refused for every equal pair
/// of keys, and the same instance number at another authority is accepted.
#[test]
fn one_endpoint_is_refused_for_every_authority_and_instance() {
    let keys = [0, 1, 2, 1_u64 << 32, u64::MAX];
    for version in [RelayVersion::V3, RelayVersion::V4] {
        for kind in [RelayKind::Subscribe, RelayKind::Unsubscribe] {
            for (local, peer) in keys.iter().flat_map(|l| keys.map(|p| (*l, p))) {
                for (source, sink) in [(1, 1), (1, 2), (0xFFFE, 0xFFFE)] {
                    let mut asked = request(version, kind);
                    asked.local_authority_key = local;
                    asked.topic.authority_key = peer;
                    (asked.source_instance, asked.sink_instance) = (source, sink);
                    let refused =
                        (local == peer && source == sink).then_some(RelayError::SharedInstance);
                    assert_eq!(SubscriptionRelay::try_build(asked).err(), refused);
                }
            }
        }
    }
}

#[test]
fn topic_refusals_are_told_apart_and_agree_with_is_valid() {
    use AuthorityClass::{Invalid, Local, Named, Wildcard};
    let v3 = RelayVersion::V3;
    let v4 = RelayVersion::V4;
    let ok = request(v4, RelayKind::Subscribe).topic;
    let check = |version, topic| TopicCheckRequest { version, topic }.validate();
    for (version, topic, error) in [
        (
            v4,
            TopicAddress {
                authority: Invalid,
                ..ok
            },
            TopicError::InvalidAuthority,
        ),
        (
            v4,
            TopicAddress {
                authority: Wildcard,
                ..ok
            },
            TopicError::WildcardAuthority,
        ),
        (
            v4,
            TopicAddress {
                authority: Local,
                ..ok
            },
            TopicError::LocalAuthority,
        ),
        (
            v4,
            TopicAddress {
                instance_id: 0,
                ..ok
            },
            TopicError::ZeroInstance,
        ),
        (
            v3,
            TopicAddress {
                instance_id: 0xFFFF,
                ..ok
            },
            TopicError::WildcardInstance,
        ),
        (
            v4,
            TopicAddress {
                service: 0xFFFF,
                ..ok
            },
            TopicError::WildcardService,
        ),
        (
            v3,
            TopicAddress { major: 0xFF, ..ok },
            TopicError::WildcardMajor,
        ),
        (
            v4,
            TopicAddress {
                resource: 0x7FFF,
                ..ok
            },
            TopicError::MethodResource,
        ),
        (
            v4,
            TopicAddress {
                resource: 0xFFFF,
                ..ok
            },
            TopicError::WildcardResource,
        ),
    ] {
        assert_eq!(check(version, topic), Err(error));
    }
    for version in [v3, v4] {
        for authority in [Local, Wildcard, Named, Invalid] {
            for instance_id in [0, 1, 0xFFFF] {
                for (service, major) in [(1, 1), (0xFFFF, 1), (1, 0xFF)] {
                    for resource in [0, 0x7FFF, 0x8000, 0xFFFF] {
                        let request = TopicCheckRequest {
                            version,
                            topic: TopicAddress {
                                authority,
                                authority_key: 2,
                                service,
                                instance_id,
                                major,
                                resource,
                            },
                        };
                        assert_eq!(request.validate().is_ok(), request.is_valid());
                    }
                }
            }
        }
    }
}

#[test]
fn errors_display_text() {
    fn check(error: impl Error) -> String {
        let text = error.to_string();
        assert!(!text.is_empty());
        text
    }
    let mut texts = vec![
        check(TableFull),
        check(StatusCodeError::Missing),
        check(StatusCodeError::Unknown),
        check(ResetError::PermissionDenied),
        check(ResetError::EpisodeExhausted),
        check(StateRefusal::StartSlotKind),
        check(StateRefusal::StopSlotKind),
        check(StateRefusal::StartSlotEpisode),
        check(StateRefusal::StopSlotEpisode),
        check(StateRefusal::StartWithoutPeerDemand),
        check(StateRefusal::StartSlotAttemptId),
        check(StateRefusal::StopSlotAttemptId),
        check(StateRefusal::DuplicateAttemptId),
        check(StateRefusal::StartSlotSequence),
        check(StateRefusal::StopSlotSequence),
        check(StateRefusal::DuplicateSequence),
        check(StateRefusal::PeerSequenceAhead),
        check(TopicError::InvalidAuthority),
        check(TopicError::WildcardAuthority),
        check(TopicError::LocalAuthority),
        check(TopicError::ZeroInstance),
        check(TopicError::WildcardInstance),
        check(TopicError::WildcardService),
        check(TopicError::WildcardMajor),
        check(TopicError::MethodResource),
        check(TopicError::WildcardResource),
        check(RelayError::SourceAuthority),
        check(RelayError::SourceInstance),
        check(RelayError::SinkAuthority),
        check(RelayError::SinkInstance),
        check(RelayError::Topic(TopicError::ZeroInstance)),
        check(RelayError::SharedInstance),
        check(RelayError::ZeroTtl),
        check(RelayError::TtlTooLong),
        check(RelayError::ExpirationTooLate),
    ];
    let refused = StatePartsError {
        refusal: StateRefusal::StopSlotKind,
        parts: SubscriptionState::<1>::new(0).into_parts(),
    };
    assert_eq!(
        refused
            .source()
            .and_then(|e| e.downcast_ref::<StateRefusal>()),
        Some(&refused.refusal)
    );
    assert_eq!(texts.len(), 35);
    assert_eq!(check(refused), StateRefusal::StopSlotKind.to_string());
    let count = texts.len();
    texts.sort();
    texts.dedup();
    assert_eq!(texts.len(), count, "two causes share one message");
    assert_eq!(format!("{:?}", RelayError::ZeroTtl), "ZeroTtl");
}
