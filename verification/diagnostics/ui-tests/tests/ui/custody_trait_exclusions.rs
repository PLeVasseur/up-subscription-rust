// SPDX-License-Identifier: Apache-2.0
use up_subscription_core::{
    HolderTable, RemoteAttempt, StateParts, StatePartsError, StateRefusal, SubscriptionRelay,
    SubscriptionState,
};

fn require_clone<T: Clone>() {}
fn require_copy<T: Copy>() {}
fn require_default<T: Default>() {}
fn require_from_parts_error<T: From<StatePartsError<4>>>() {}

fn main() {
    require_clone::<HolderTable<4>>();
    require_clone::<SubscriptionRelay>();
    require_clone::<RemoteAttempt>();
    require_clone::<StateParts<4>>();
    require_clone::<StatePartsError<4>>();
    require_clone::<SubscriptionState<4>>();

    require_copy::<HolderTable<4>>();
    require_copy::<SubscriptionRelay>();
    require_copy::<RemoteAttempt>();
    require_copy::<StateParts<4>>();
    require_copy::<StatePartsError<4>>();
    require_copy::<SubscriptionState<4>>();

    require_default::<SubscriptionState<4>>();
    require_default::<StateParts<4>>();
    require_default::<SubscriptionRelay>();
    require_default::<RemoteAttempt>();

    // Converting `StatePartsError` to `StateRefusal` via `From` must not exist,
    // because silent conversion would drop move-only `StateParts`.
    require_from_parts_error::<StateRefusal>();
}
