// SPDX-License-Identifier: Apache-2.0
use up_subscription_core::{
    AttemptPhase, ExpiryWindow, HolderTable, RelayKind, RelayVersion, RemoteAttempt,
    SubscriptionRelay, SubscriptionState, TopicAddress,
};

fn mutate_private_fields(
    table: HolderTable<4>,
    mut relay: SubscriptionRelay,
    topic: TopicAddress,
    mut attempt: RemoteAttempt,
    mut state: SubscriptionState<4>,
) {
    let _ = &table.slots;

    relay.relay_version = RelayVersion::V3;
    relay.command = RelayKind::Unsubscribe;
    relay.local_instance = 0;
    relay.remote_instance = 0;
    relay.topic = topic;
    relay.request_ttl_ms = 0;
    relay.payload_window = ExpiryWindow::unbounded();

    attempt.wire_id = 0;
    attempt.generation = 0;
    attempt.command = RelayKind::Unsubscribe;
    attempt.retry_due_ms = 0;
    attempt.options = ExpiryWindow::unbounded();
    attempt.lifecycle = AttemptPhase::Live;
    attempt.transport_sequence = 0;
    attempt.request_deadline_ms = u64::MAX;

    state.parts.now_ms = 999;
}

fn main() {
    let _ = mutate_private_fields;
}
