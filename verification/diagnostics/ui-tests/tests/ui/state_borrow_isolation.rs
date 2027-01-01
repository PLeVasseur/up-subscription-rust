// SPDX-License-Identifier: Apache-2.0
use up_subscription_core::{RelayVersion, SubscriptionState};

fn cannot_mutate_borrowed_holders(state: &SubscriptionState<4>) {
    let _ = state.holders().remove(1);
    state.holders().expire(10);
}

fn cannot_mutate_borrowed_attempts(state: &SubscriptionState<4>) {
    if let Some(start) = state.current_start() {
        start.time_out(RelayVersion::V4, 10, 0);
    }
    if let Some(stop) = state.active_stop() {
        stop.supersede();
    }
    if let Some(live) = state.live_start() {
        live.queue(0);
    }
}

fn cannot_age_while_holders_borrowed(mut state: SubscriptionState<4>) -> usize {
    let holders = state.holders();
    state.age(10);
    holders.len()
}

fn cannot_move_state_while_holders_borrowed(state: SubscriptionState<4>) -> usize {
    let holders = state.holders();
    let _ = state.into_parts();
    holders.len()
}

fn cannot_fire_timer_while_live_start_borrowed(mut state: SubscriptionState<4>) -> Option<u64> {
    let live = state.live_start();
    state.fire_timer(RelayVersion::V4, 0);
    live.map(|a| a.attempt_id())
}

fn main() {
    let _ = (
        cannot_mutate_borrowed_holders,
        cannot_mutate_borrowed_attempts,
        cannot_age_while_holders_borrowed,
        cannot_move_state_while_holders_borrowed,
        cannot_fire_timer_while_live_start_borrowed,
    );
}
