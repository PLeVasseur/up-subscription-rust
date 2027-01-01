// SPDX-License-Identifier: Apache-2.0
use up_subscription_core::{
    AttemptPhase, AuthorityClass, ExpiryWindow, HolderTable, RelayKind, RelayVersion,
    RemoteAttempt, SubscriptionRelay, SubscriptionState, TopicAddress,
};

fn forge_invariants() {
    let _table = HolderTable::<0> { slots: [] };

    let topic = TopicAddress {
        authority: AuthorityClass::Named,
        authority_key: 2,
        service: 9,
        instance_id: 1,
        major: 1,
        resource: 0x8000,
    };

    let _relay = SubscriptionRelay {
        relay_version: RelayVersion::V4,
        command: RelayKind::Subscribe,
        local_instance: 0,
        remote_instance: 0,
        topic,
        request_ttl_ms: 0,
        payload_window: ExpiryWindow::unbounded(),
    };

    let _attempt = RemoteAttempt {
        wire_id: 0,
        generation: 0,
        command: RelayKind::Subscribe,
        retry_due_ms: 0,
        options: ExpiryWindow::unbounded(),
        lifecycle: AttemptPhase::Live,
        transport_sequence: 0,
        request_deadline_ms: u64::MAX,
    };

    let parts = SubscriptionState::<4>::new(0).into_parts();
    let _state = SubscriptionState::<4> { parts };
}

fn main() {
    forge_invariants();
}
