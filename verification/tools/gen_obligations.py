#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate verification/obligations.json and the witness section of UpSubscriptionCore/Witness.lean
from one table: (rust path, theorem, extracted function, spec anchor, witness arguments)."""
import json, sys
from pathlib import Path

S = "UPProtocol.Execution.Subscription."
E = "UPProtocol.Execution."
F = "UpSubscriptionCore."
ROWS = [
 # expiry
 ("expiry::ExpiryWindow::unbounded", "ExpiryWindow_unbounded_spec", "expiry.ExpiryWindow.impl.unbounded", S+"Options.mk", ""),
 ("expiry::ExpiryWindow::is_alive", "ExpiryWindow_is_alive_spec", "expiry.ExpiryWindow.impl.is_alive", S+"alive", "w1 999#u64"),
 ("expiry::ExpiryWindow::covers", "ExpiryWindow_covers_spec", "expiry.ExpiryWindow.impl.covers", S+"covers", "w1 w2"),
 ("expiry::ExpiryWindow::merge", "ExpiryWindow_merge_spec", "expiry.ExpiryWindow.impl.merge", S+"mergeOptions", "w1 w2 (absHolder key h2) rfl"),
 # relay
 ("relay::RelayKind::admits_window", "RelayKind_admits_window_spec", "relay.RelayKind.impl.admits_window", S+"Options.validFor", ".Subscribe w1"),
 ("relay::AuthorityClass::is_valid_host", "AuthorityClass_is_valid_host_spec", "relay.AuthorityClass.impl.is_valid_host", E+"validHost", "\"a\""),
 ("relay::AuthorityClass::is_named", "AuthorityClass_is_named_spec", "relay.AuthorityClass.impl.is_named", E+"validHost", "\"a\""),
 ("relay::TopicCheckRequest::is_valid", "TopicCheckRequest_is_valid_spec", "relay.TopicCheckRequest.impl.is_valid", S+"validTopic", "check1 u1 topic1_matches"),
 ("relay::TopicCheckRequest::validate", "TopicCheckRequest_validate_spec", "relay.TopicCheckRequest.impl.validate", S+"validTopic", "check1 u1 topic1_matches"),
 ("relay::is_valid_ttl", "is_valid_ttl_spec", "relay.is_valid_ttl", S+"validTTL", "1000#u64"),
 ("relay::SubscriptionRelay::try_build", "SubscriptionRelay_try_build_spec", "relay.SubscriptionRelay.impl.try_build", S+"relay", "authorityOf authorityOf_inj req1 \"a\" u1 rfl rfl (by decide) topic1_matches"),
 ("relay::SubscriptionRelay::build", "SubscriptionRelay_build_spec", "relay.SubscriptionRelay.impl.build", S+"relay", "authorityOf authorityOf_inj req1 \"a\" u1 rfl rfl (by decide) topic1_matches"),
 ("relay::SubscriptionRelay::topic", "SubscriptionRelay_topic_spec", "relay.SubscriptionRelay.impl.topic", E+"Proto.uri", "authorityOf authorityOf_inj req1 \"a\" u1 rfl rfl (by decide) topic1_matches (relayFor topic1) req1_accepted"),
 ("relay::TopicRelation::code", "TopicRelation_code_spec", "relay.TopicRelation.impl.code", S+"tag", ".Active .V4"),
 ("relay::TopicRelation::from_code", "TopicRelation_from_code_spec", "relay.TopicRelation.impl.from_code", S+"decode", ".V3 none"),
 ("relay::TopicRelation::try_from_code", "TopicRelation_try_from_code_spec", "relay.TopicRelation.impl.try_from_code", S+"decode", ".V4 none"),
 # holders
 ("holders::SubscriberHolder::is_sample_due", "SubscriberHolder_is_sample_due_spec", "holders.SubscriberHolder.impl.is_sample_due", S+"sample", "p0 key sSample h1 .V4 5#u64 h1_agree rfl rfl rfl"),
 ("holders::HolderTable::new", "HolderTable_new_spec", "holders.HolderTable.impl.new", S+"Holder", "(H := 2#usize) key"),
 ("holders::HolderTable::default", "HolderTable_default_spec", "holders.HolderTable.Insts.CoreDefaultDefault.default", S+"Holder", "(H := 2#usize) key"),
 ("holders::HolderTable::len", "HolderTable_len_spec", "holders.HolderTable.impl.len", S+"Holder", "key t1"),
 ("holders::HolderTable::is_empty", "HolderTable_is_empty_spec", "holders.HolderTable.impl.is_empty", S+"Holder", "key t1"),
 ("holders::HolderTable::read_status", "HolderTable_read_status_spec", "holders.HolderTable.impl.read_status", S+"State.readUri", "p0 s1 key key_inj t1 1#u64 rfl (by decide)"),
 ("holders::HolderTable::has_peer_demand", "HolderTable_has_peer_demand_spec", "holders.HolderTable.impl.has_peer_demand", S+"State.demand", "p0 s1 key t1 rfl t1_agree"),
 ("holders::HolderTable::has_alive_holder", "HolderTable_has_alive_holder_spec", "holders.HolderTable.impl.has_alive_holder", S+"alive", "key t1 999#u64"),
 ("holders::HolderTable::aggregate_peer_demand", "HolderTable_aggregate_peer_demand_spec", "holders.HolderTable.impl.aggregate_peer_demand", S+"aggregate", "p0 s1 key t1 tp0 rfl t1_agree tp0_matches"),
 ("holders::HolderTable::covers_peer_demand", "HolderTable_covers_peer_demand_spec", "holders.HolderTable.impl.covers_peer_demand", S+"covers", "p0 s1 key t1 5#u64 w2 rfl t1_agree"),
 ("holders::HolderTable::is_stop_due", "HolderTable_is_stop_due_refines", "holders.HolderTable.impl.is_stop_due", S+"stopDue", "p0 s1 key key_inj t1 tp0 1#u64 rfl t1_agree tp0_matches"),
 ("holders::HolderTable::upsert", "HolderTable_upsert_spec", "holders.HolderTable.impl.upsert", S+"Holder.uri", "p0 key key_inj t1 h2 t1_agree h2_agree"),
 ("holders::HolderTable::remove", "HolderTable_remove_spec", "holders.HolderTable.impl.remove", S+"Holder.uri", "p0 key key_inj t1 1#u64 t1_agree"),
 ("holders::HolderTable::expire", "HolderTable_expire_spec", "holders.HolderTable.impl.expire", S+"alive", "key t1 2000#u64"),
 ("holders::HolderTable::set_peer_status", "HolderTable_set_peer_status_spec", "holders.HolderTable.impl.set_peer_status", S+"Policy.usesPeer", "p0 key t1 .Pending t1_agree"),
 # state: attempts
 ("state::RemoteAttempt::attempt_id", "RemoteAttempt_attempt_id_obs", "state.RemoteAttempt.impl.attempt_id", S+"Call.id", "a1"),
 ("state::RemoteAttempt::episode", "RemoteAttempt_episode_obs", "state.RemoteAttempt.impl.episode", S+"Call.episode", "a1"),
 ("state::RemoteAttempt::kind", "RemoteAttempt_kind_obs", "state.RemoteAttempt.impl.kind", S+"Call.kind", "a1"),
 ("state::RemoteAttempt::due_ms", "RemoteAttempt_due_ms_obs", "state.RemoteAttempt.impl.due_ms", S+"Call.due", "a1"),
 ("state::RemoteAttempt::window", "RemoteAttempt_window_obs", "state.RemoteAttempt.impl.window", S+"Call.options", "a1"),
 ("state::RemoteAttempt::phase", "RemoteAttempt_phase_obs", "state.RemoteAttempt.impl.phase", S+"Call.phase", "a1"),
 ("state::RemoteAttempt::sequence", "RemoteAttempt_sequence_obs", "state.RemoteAttempt.impl.sequence", S+"Call.seq", "a1"),
 ("state::RemoteAttempt::rpc_due_ms", "RemoteAttempt_rpc_due_ms_obs", "state.RemoteAttempt.impl.rpc_due_ms", S+"Call.rpcDue", "a1"),
 ("state::RemoteAttempt::time_out", "RemoteAttempt_time_out_spec", "state.RemoteAttempt.impl.time_out", S+"timeout", "p0 a1 .V4 300000#u64 3#u64 rfl"),
 ("state::RemoteAttempt::queue", "RemoteAttempt_queue_spec", "state.RemoteAttempt.impl.queue", S+"step", "p0 a1 3#u64 sCall rfl"),
 ("state::RemoteAttempt::supersede", "RemoteAttempt_supersede_spec", "state.RemoteAttempt.impl.supersede", S+"supersede", "a1"),
 # state: subscription state
 ("state::SubscriptionState::new", "SubscriptionState_new_spec", "state.SubscriptionState.impl.new", S+"State.mk", "(H := 2#usize) p0 key 0#u64"),
 ("state::SubscriptionState::now_ms", "SubscriptionState_now_ms_obs", "state.SubscriptionState.impl.now_ms", S+"State.now", "r1_refines"),
 ("state::SubscriptionState::holders", "SubscriptionState_holders_obs", "state.SubscriptionState.impl.holders", S+"State.holders", "r1_refines"),
 ("state::SubscriptionState::remote_status", "SubscriptionState_remote_status_obs", "state.SubscriptionState.impl.remote_status", S+"State.remoteStatus", "r1_refines"),
 ("state::SubscriptionState::established", "SubscriptionState_established_obs", "state.SubscriptionState.impl.established", S+"State.established", "r1_refines"),
 ("state::SubscriptionState::promised", "SubscriptionState_promised_obs", "state.SubscriptionState.impl.promised", S+"State.promised", "r1_refines"),
 ("state::SubscriptionState::episode", "SubscriptionState_episode_obs", "state.SubscriptionState.impl.episode", S+"State.episode", "r1_refines"),
 ("state::SubscriptionState::next_attempt_id", "SubscriptionState_next_attempt_id_obs", "state.SubscriptionState.impl.next_attempt_id", S+"State.next", "r1_refines"),
 ("state::SubscriptionState::current_start", "SubscriptionState_current_start_obs", "state.SubscriptionState.impl.current_start", S+"State.calls", "r1_refines"),
 ("state::SubscriptionState::active_stop", "SubscriptionState_active_stop_obs", "state.SubscriptionState.impl.active_stop", S+"State.calls", "r1_refines"),
 ("state::SubscriptionState::stop_debt", "SubscriptionState_stop_debt_obs", "state.SubscriptionState.impl.stop_debt", S+"State.unresolved", "r1_refines"),
 ("state::SubscriptionState::next_stop_cmd", "SubscriptionState_next_stop_cmd_obs", "state.SubscriptionState.impl.next_stop_cmd", S+"State.nextCmd", "r1_refines"),
 ("state::SubscriptionState::failed", "SubscriptionState_failed_obs", "state.SubscriptionState.impl.failed", S+"State.failed", "r1_refines"),
 ("state::SubscriptionState::remote_pending", "SubscriptionState_remote_pending_obs", "state.SubscriptionState.impl.remote_pending", S+"State.remotePending", "r1_refines"),
 ("state::SubscriptionState::sequence", "SubscriptionState_sequence_obs", "state.SubscriptionState.impl.sequence", S+"State.seq", "r1_refines"),
 ("state::SubscriptionState::peer_sequence", "SubscriptionState_peer_sequence_obs", "state.SubscriptionState.impl.peer_sequence", S+"State.peerSeq", "r1_refines"),
 ("state::SubscriptionState::live_start", "SubscriptionState_live_start_spec", "state.SubscriptionState.impl.live_start", S+"currentStart", "p0 key r1 s1 r1_refines"),
 ("state::SubscriptionState::has_stop_debt", "SubscriptionState_has_stop_debt_spec", "state.SubscriptionState.impl.has_stop_debt", S+"State.debt", "p0 key r1 s1 r1_refines"),
 ("state::SubscriptionState::needs_remote_start", "SubscriptionState_needs_remote_start_spec", "state.SubscriptionState.impl.needs_remote_start", S+"needsStart", "p0 key r1 s1 r1_refines tp0 tp0_matches t1 t1_agree"),
 ("state::SubscriptionState::is_attempt_required", "SubscriptionState_is_attempt_required_spec", "state.SubscriptionState.impl.is_attempt_required", S+"required", "p0 key r1 s1 r1_refines a1"),
 ("state::SubscriptionState::plan_attempt", "SubscriptionState_plan_attempt_spec", "state.SubscriptionState.impl.plan_attempt", S+"newCall", "p0 key r1 s1 r1_refines .Subscribe timing0 w1 rfl rfl"),
 ("state::SubscriptionState::is_expiry_stop_due", "SubscriptionState_is_expiry_stop_due_spec", "state.SubscriptionState.impl.is_expiry_stop_due", S+"expiryStopDue", "p0 key r1 s1Lease r1_refines_lease tp0 tp0_matches 1500#u64 true rfl"),
 ("state::SubscriptionState::age", "SubscriptionState_age_spec", "state.SubscriptionState.impl.age", S+"ageAll", "p0 key r1 s1 r1_refines 5#u64"),
 ("state::SubscriptionState::apply_fanout", "SubscriptionState_apply_fanout_spec", "state.SubscriptionState.impl.apply_fanout", S+"fanout", "p0 key r1 s1 r1_refines .Active w1 3"),
 ("state::SubscriptionState::fire_timer", "SubscriptionState_fire_timer_spec", "state.SubscriptionState.impl.fire_timer", S+"step", "p0 key r1 s1 r1_refines .V4 rfl 3#u64"),
 ("state::SubscriptionState::queue_retry", "SubscriptionState_queue_retry_spec", "state.SubscriptionState.impl.queue_retry", S+"step", "p0 key r1 s1 r1_refines 3#u64"),
 ("state::SubscriptionState::reset", "SubscriptionState_reset_spec", "state.SubscriptionState.impl.reset", S+"step", "p0 key r1 s1 r1_refines 0#u16"),
]

def main(out_json: Path, witness_tail: Path) -> None:
    obl = {"schema": "up-verify-harness-obligations-v1", "spec_prefix": "UPProtocol.Spec",
           "witness_module": "UpSubscriptionCore.Witness", "obligations": []}
    lines = []
    seen = set()
    for rust, thm, fn, spec, args in ROWS:
        w = thm.rsplit("_", 1)[0] + "_w"
        assert w not in seen, w
        seen.add(w)
        obl["obligations"].append({"rust": rust, "theorem": F + thm, "function": F + fn, "spec": spec,
                                   "witness": "UpSubscriptionCore.Witness." + w})
        call = f"{thm} {args}".strip()
        lines.append(f"theorem {w} : type_of% ({call}) :=\n  {call}\n")
    out_json.write_text(json.dumps(obl, indent=1) + "\n", encoding="utf-8")
    witness_tail.write_text("\n".join(lines), encoding="utf-8")
    print(f"{len(ROWS)} obligations")

if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
