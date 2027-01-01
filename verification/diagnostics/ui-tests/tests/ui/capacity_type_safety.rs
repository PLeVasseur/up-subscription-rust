// SPDX-License-Identifier: Apache-2.0
use up_subscription_core::{
    HolderTable, RelayVersion, StateParts, SubscriptionState, TopicPolicy,
};

fn mismatched_from_parts(parts: StateParts<4>) {
    let _ = SubscriptionState::<2>::from_parts(parts);
}

fn mismatched_needs_remote_start(
    state: &SubscriptionState<2>,
    incoming: &HolderTable<4>,
) -> bool {
    let policy = TopicPolicy {
        version: RelayVersion::V4,
        remote: true,
        indefinite: false,
    };
    state.needs_remote_start(policy, incoming)
}

fn mismatched_table_equality(a: &HolderTable<2>, b: &HolderTable<4>) -> bool {
    a == b
}

fn main() {
    let _ = (
        mismatched_from_parts,
        mismatched_needs_remote_start,
        mismatched_table_equality,
    );
}
