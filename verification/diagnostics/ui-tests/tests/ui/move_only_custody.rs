// SPDX-License-Identifier: Apache-2.0
use up_subscription_core::{
    HolderTable, RemoteAttempt, StateParts, StatePartsError, SubscriptionRelay, SubscriptionState,
};

fn table_twice(table: HolderTable<4>) -> (HolderTable<4>, HolderTable<4>) {
    (table, table)
}

fn relay_twice(relay: SubscriptionRelay) -> (SubscriptionRelay, SubscriptionRelay) {
    (relay, relay)
}

fn attempt_twice(attempt: RemoteAttempt) -> (RemoteAttempt, RemoteAttempt) {
    (attempt, attempt)
}

fn parts_use_after_from_parts(parts: StateParts<4>) -> u64 {
    let _ = SubscriptionState::from_parts(parts);
    parts.now_ms
}

fn parts_error_twice(err: StatePartsError<4>) -> (StatePartsError<4>, StatePartsError<4>) {
    (err, err)
}

fn state_use_after_into_parts(state: SubscriptionState<4>) -> u64 {
    let _ = state.into_parts();
    state.now_ms()
}

fn main() {
    let _ = (
        table_twice,
        relay_twice,
        attempt_twice,
        parts_use_after_from_parts,
        parts_error_twice,
        state_use_after_into_parts,
    );
}
