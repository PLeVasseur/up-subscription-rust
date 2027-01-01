// SPDX-License-Identifier: Apache-2.0
use up_subscription_core::expiry::ExpiryWindow;
use up_subscription_core::holders::HolderTable;
use up_subscription_core::relay::SubscriptionRelay;
use up_subscription_core::state::SubscriptionState;

fn main() {
    let _ = (
        core::any::type_name::<ExpiryWindow>(),
        core::any::type_name::<HolderTable<4>>(),
        core::any::type_name::<SubscriptionRelay>(),
        core::any::type_name::<SubscriptionState<4>>(),
    );
}
