// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Contributors to the Eclipse uProtocol Project

//! The holder table behaves the same at every capacity `H`, including `0` and `1`.

use up_subscription_core::{
    ExpiryWindow, HolderTable, RelayVersion, SubscriberHolder, SubscriptionState, TableFull,
    TopicPolicy, TopicRelation,
};

const V4_REMOTE: TopicPolicy = TopicPolicy {
    version: RelayVersion::V4,
    remote: true,
    indefinite: false,
};

fn holder(key: u32, uses_peer: bool, expiry_ms: u64) -> SubscriberHolder {
    SubscriberHolder {
        client_id: key,
        caller_key: u64::from(key),
        uses_peer,
        remote_forwarding: false,
        status: TopicRelation::Active,
        window: ExpiryWindow {
            expiry_ms: Some(expiry_ms),
            period_ms: None,
        },
        last_sample_ms: None,
    }
}

fn keys<const H: usize>(t: &HolderTable<H>) -> Vec<u64> {
    (0..H)
        .filter_map(|i| t.row(i))
        .map(|h| h.caller_key)
        .collect()
}

/// Fill a table of capacity `H` one caller at a time, then check refusal and order.
fn fill_and_refuse<const H: usize>() {
    let mut t: HolderTable<H> = HolderTable::new();
    assert!(t.is_empty() && t.row(H).is_none());
    let cap = u32::try_from(H).unwrap_or(0);
    assert_eq!(usize::try_from(cap), Ok(H));
    for key in 1..=cap {
        assert!(t
            .upsert(holder(key, key % 2 == 1, u64::from(key).wrapping_add(100)))
            .is_ok());
    }
    assert_eq!(t.len(), H);
    let expected: Vec<u64> = (1..=u64::from(cap)).rev().collect();
    assert_eq!(keys(&t), expected);
    // A new caller is refused unchanged; renewing a tracked caller still fits.
    assert!(t.upsert(holder(99, true, 1)) == Err(TableFull));
    assert_eq!(keys(&t), expected);
    if H > 0 {
        assert!(t.upsert(holder(1, true, 7)).is_ok());
        assert_eq!(keys(&t).first(), Some(&1));
        assert_eq!(t.len(), H);
        assert!(t.remove(1).is_some() && t.remove(1).is_none());
        assert_eq!(t.len(), H.wrapping_sub(1));
        assert!(t.read_status(1) == TopicRelation::Off);
    }
    t.expire(105);
    assert!(keys(&t).iter().all(|k| k.wrapping_add(100) >= 105));
    t.set_peer_status(TopicRelation::Pending);
    assert!((0..H)
        .filter_map(|i| t.row(i))
        .all(|h| (h.status == TopicRelation::Pending) == h.uses_peer));
    let _ = t.aggregate_peer_demand(V4_REMOTE);
    let s: SubscriptionState<H> = SubscriptionState::new(0);
    assert!(s.holders().is_empty());
}

#[test]
fn every_capacity_fills_refuses_and_compacts() {
    fill_and_refuse::<0>();
    fill_and_refuse::<1>();
    fill_and_refuse::<2>();
    fill_and_refuse::<4>();
    fill_and_refuse::<7>();
}

#[test]
fn zero_capacity_refuses_every_join() {
    let mut t: HolderTable<0> = HolderTable::default();
    assert!(t.upsert(holder(1, true, 1)) == Err(TableFull));
    assert!(!t.has_peer_demand() && !t.has_alive_holder(0));
    assert!(!SubscriptionState::<0>::new(0).is_leave_stop_due(V4_REMOTE, 1, false));
    assert!(!SubscriptionState::<0>::new(0).is_leave_stop_due(V4_REMOTE, 1, true));
    assert!(t.aggregate_peer_demand(V4_REMOTE) == ExpiryWindow::unbounded());
}

#[test]
fn compaction_keeps_relative_order_after_removals() {
    let mut t: HolderTable<5> = HolderTable::new();
    for key in [1, 2, 3, 4, 5] {
        assert!(t.upsert(holder(key, true, 1_000)).is_ok());
    }
    assert!(t.remove(3).is_some() && t.remove(5).is_some());
    assert_eq!(keys(&t), vec![4, 2, 1]);
    assert!(t.upsert(holder(2, false, 1_000)).is_ok());
    assert_eq!(keys(&t), vec![2, 4, 1]);
    assert!(t.upsert(holder(6, true, 1_000)).is_ok());
    assert!(t.upsert(holder(7, true, 1_000)).is_ok());
    assert_eq!(keys(&t), vec![7, 6, 2, 4, 1]);
    assert!(t.upsert(holder(8, true, 1_000)) == Err(TableFull));
}
