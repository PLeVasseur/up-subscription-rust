// Copyright (c) 2026 Contributors to the Eclipse uProtocol Project
// SPDX-License-Identifier: Apache-2.0

//! Status code points, topic and relay checks, expiry windows, and value equality.
#![expect(clippy::unreachable, reason = "the fixtures are valid by construction")]

use up_subscription_core::{
    is_valid_ttl, AttemptPhase, AuthorityClass, ExpiryWindow, RelayKind, RelayRequest,
    RelayVersion, ResetCaller, ResetError, StateRefusal, StopDebt, SubscriberHolder,
    SubscriptionRelay, TableFull, TopicAddress, TopicCheckRequest, TopicRelation,
    DEFAULT_RELAY_TTL_MS, MAX_RELAY_TTL_MS, MAX_TIMESTAMP_MS, SERVICE_CALLER_TYPE,
};

fn window(expiry_ms: Option<u64>, period_ms: Option<u32>) -> ExpiryWindow {
    ExpiryWindow {
        expiry_ms,
        period_ms,
    }
}

#[test]
fn value_types_compare_by_value() {
    assert!(RelayVersion::V3 == RelayVersion::V3 && RelayVersion::V3 != RelayVersion::V4);
    assert!(TopicRelation::Pending == TopicRelation::Pending);
    assert!(TopicRelation::Off != TopicRelation::Active);
    assert!(RelayKind::Subscribe != RelayKind::Unsubscribe);
    assert!(AuthorityClass::Named == AuthorityClass::Named);
    assert!(AuthorityClass::Local != AuthorityClass::Wildcard);
    assert!(AttemptPhase::Queued == AttemptPhase::Queued);
    assert!(AttemptPhase::Live != AttemptPhase::TimedOut);
    assert!(window(Some(1), None) == window(Some(1), None));
    assert!(window(Some(1), None) != window(None, None));
    assert!(window(None, Some(3)) != window(None, Some(4)));
    let cleared = StopDebt {
        unresolved: false,
        pending_stop_count: 0,
        latest_confirmed: false,
    };
    assert!(StopDebt::cleared() == cleared);
    assert!(
        StopDebt {
            pending_stop_count: 1,
            ..cleared
        } != cleared
    );
    let h = SubscriberHolder {
        client_id: 7,
        caller_key: 7,
        uses_peer: true,
        remote_forwarding: true,
        status: TopicRelation::Active,
        window: window(None, None),
        last_sample_ms: None,
    };
    assert!(
        h == h
            && h != SubscriberHolder {
                last_sample_ms: Some(1),
                ..h
            }
    );
    assert!(
        h != SubscriberHolder {
            remote_forwarding: false,
            ..h
        }
    );
    assert!(TableFull == TableFull);
    assert!(StateRefusal::StartSlotKind != StateRefusal::StopSlotKind);
    assert!(ResetError::PermissionDenied != ResetError::EpisodeExhausted);
    assert!(ResetCaller::from_caller_type(SERVICE_CALLER_TYPE) == ResetCaller::Service);
    assert!(ResetCaller::from_caller_type(1) == ResetCaller::Other);
    assert_eq!(RelayVersion::V3.major(), 3);
    assert_eq!(RelayVersion::V4.major(), 4);
}

#[test]
fn relay_status_code_points_and_ttl() {
    let tags = [(RelayVersion::V3, [0, 1, 2]), (RelayVersion::V4, [1, 2, 3])];
    let rels = [
        TopicRelation::Off,
        TopicRelation::Pending,
        TopicRelation::Active,
    ];
    for (v, codes) in tags {
        for (r, c) in rels.iter().zip(codes) {
            assert_eq!(r.code(v), c);
            assert!(TopicRelation::from_code(v, Some(u64::from(c))) == Some(*r));
        }
        assert!(TopicRelation::from_code(v, Some(4)).is_none());
    }
    assert!(TopicRelation::from_code(RelayVersion::V3, None) == Some(TopicRelation::Off));
    assert!(TopicRelation::from_code(RelayVersion::V4, None).is_none());
    assert!(TopicRelation::from_code(RelayVersion::V4, Some(0)).is_none());

    assert!(!is_valid_ttl(0) && is_valid_ttl(1) && is_valid_ttl(MAX_RELAY_TTL_MS));
    assert!(!is_valid_ttl(MAX_RELAY_TTL_MS.wrapping_add(1)));
    assert!(is_valid_ttl(u64::from(DEFAULT_RELAY_TTL_MS)));
}

#[test]
fn relay_options_and_build() {
    let w = window(Some(1_500), Some(5));
    assert!(RelayKind::Unsubscribe.admits_window(window(Some(u64::MAX), None)));
    assert!(
        !RelayKind::Subscribe.admits_window(window(Some(MAX_TIMESTAMP_MS.wrapping_add(1)), None))
    );
    assert!(RelayKind::Subscribe.admits_window(window(Some(MAX_TIMESTAMP_MS), None)));
    assert_eq!(
        (
            RelayKind::Subscribe.method_resource(),
            RelayKind::Unsubscribe.method_resource()
        ),
        (1, 2)
    );

    let topic = TopicAddress {
        authority: AuthorityClass::Named,
        authority_key: 2,
        service: 9,
        instance_id: 1,
        major: 1,
        resource: 0x8000,
    };
    let check = |version, topic| TopicCheckRequest { version, topic }.is_valid();
    assert!(check(RelayVersion::V3, topic) && check(RelayVersion::V4, topic));
    let local_topic = TopicAddress {
        authority: AuthorityClass::Local,
        ..topic
    };
    assert!(check(RelayVersion::V3, local_topic) && !check(RelayVersion::V4, local_topic));
    let wildcard_instance = TopicAddress {
        instance_id: 0xFFFF,
        major: 0xFF,
        ..topic
    };
    assert!(!check(RelayVersion::V3, wildcard_instance));
    assert!(check(RelayVersion::V4, wildcard_instance));
    for bad in [
        TopicAddress {
            authority: AuthorityClass::Wildcard,
            ..topic
        },
        TopicAddress {
            authority: AuthorityClass::Invalid,
            ..topic
        },
        TopicAddress {
            instance_id: 0,
            ..topic
        },
        TopicAddress {
            service: 0xFFFF,
            ..topic
        },
        TopicAddress {
            resource: 0x7FFF,
            ..topic
        },
        TopicAddress {
            resource: 0xFFFF,
            ..topic
        },
    ] {
        assert!(!check(RelayVersion::V3, bad) && !check(RelayVersion::V4, bad));
    }

    let request = RelayRequest {
        version: RelayVersion::V3,
        kind: RelayKind::Unsubscribe,
        local_authority: AuthorityClass::Named,
        local_authority_key: 1,
        source_instance: 1,
        sink_instance: 2,
        topic,
        window: w,
        ttl_ms: 1_000,
    };
    let Some(relay) = SubscriptionRelay::build(request) else {
        unreachable!("valid v3 stop relay")
    };
    assert!(relay.version() == RelayVersion::V3 && relay.kind() == RelayKind::Unsubscribe);
    let fields = (
        relay.source_instance(),
        relay.sink_instance(),
        relay.major_version(),
        relay.sink_resource(),
        relay.ttl_ms(),
    );
    assert_eq!(fields, (1, 2, 3, 2, 1_000));
    assert!(relay.window() == ExpiryWindow::unbounded());
    assert_eq!(relay.topic(), topic);
    let start = RelayRequest {
        version: RelayVersion::V4,
        kind: RelayKind::Subscribe,
        ..request
    };
    let Some(start) = SubscriptionRelay::build(start) else {
        unreachable!("valid v4 start relay")
    };
    assert_eq!((start.major_version(), start.sink_resource()), (4, 1));
    assert!(start.window() == w);
    let same_host_same_instance = RelayRequest {
        local_authority_key: 2,
        sink_instance: 1,
        ..request
    };
    assert!(SubscriptionRelay::build(same_host_same_instance).is_none());
    assert!(SubscriptionRelay::build(RelayRequest {
        local_authority_key: 2,
        ..request
    })
    .is_some());
    let unnamed = RelayRequest {
        local_authority: AuthorityClass::Local,
        ..request
    };
    assert!(SubscriptionRelay::build(unnamed).is_none());
    assert!(SubscriptionRelay::build(RelayRequest {
        source_instance: 0xFFFF,
        ..request
    })
    .is_none());
    assert!(SubscriptionRelay::build(RelayRequest {
        sink_instance: 0,
        ..request
    })
    .is_none());
    assert!(SubscriptionRelay::build(RelayRequest {
        topic: local_topic,
        ..request
    })
    .is_none());
    let long = RelayRequest {
        ttl_ms: MAX_RELAY_TTL_MS.wrapping_add(1),
        ..request
    };
    assert!(SubscriptionRelay::build(long).is_none());
    let late = RelayRequest {
        kind: RelayKind::Subscribe,
        window: window(Some(MAX_TIMESTAMP_MS.wrapping_add(1)), None),
        ..request
    };
    assert!(SubscriptionRelay::build(late).is_none());
    assert!(SubscriptionRelay::build(RelayRequest {
        kind: RelayKind::Unsubscribe,
        ..late
    })
    .is_some());
}

#[test]
fn expiry_windows() {
    let w = window(Some(10), Some(5));
    assert!(w.is_alive(10) && !w.is_alive(11) && window(None, None).is_alive(u64::MAX));
    assert!(window(None, None).covers(w) && w.covers(window(Some(10), Some(5))));
    assert!(!w.covers(window(Some(11), Some(5))) && !w.covers(window(Some(10), Some(4))));
    assert!(!w.covers(window(None, Some(5))) && !w.covers(window(Some(10), None)));
    assert!(w.merge(window(Some(20), Some(2))) == window(Some(20), Some(2)));
    assert!(w.merge(window(None, Some(9))) == window(None, Some(5)));
    assert!(w.merge(window(Some(3), None)) == window(Some(10), None));
    assert!(ExpiryWindow::unbounded() == window(None, None));
}
