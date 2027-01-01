-- SPDX-License-Identifier: Apache-2.0
import UpSubscriptionCore.Equality
import UpSubscriptionCore.LastHolder
import UpSubscriptionCore.Relay
import UpSubscriptionCore.State

/-!
# Non-vacuity witnesses (A01)

Every public operation's refinement theorem is applied here to concrete values, so the
premises of every refinement theorem are inhabited. The fixture is the default spec policy `p0`
(v4, local host `a`, topic host `b`, a distinct peer), an injective caller map `key`, a holder
table of capacity 2 holding one peer-dependent subscriber `h1`, and the state `r1` that holds it,
which refines the spec state `s1` (`r1_refines`). Authority names are read through the injective
table `authorityOf` (key 1 is the local host `a`, key 2 the topic host `b`). Each witness theorem's
proof term is the refinement theorem applied to its arguments.
The hand-written fixtures below precede the 87 concrete operation witnesses.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Execution UPProtocol.Execution.Subscription
open UpSubscriptionCore

namespace UpSubscriptionCore.Witness

/-- The default spec policy: v4, local host `a`, topic `//b/1/1/8000`, a distinct remote peer. -/
def p0 : Policy := {}

/-- A nonempty host name whose length encodes `n`. -/
def hostOf (n : Nat) : String := String.ofList (List.replicate (n + 1) 'c')

theorem hostOf_inj : Function.Injective hostOf := by
  intro a b h
  have := congrArg String.length h
  simp [hostOf] at this
  exact this

/-- Canonical caller URI of caller key `k`. -/
def key : Std.U64 → Uri := fun k => ⟨hostOf k.val, 1, 1, 1, 0⟩

theorem key_inj : Function.Injective key := by
  intro a b h
  have hv : a.val = b.val := hostOf_inj (congrArg Uri.host h)
  scalar_tac

/-- Lifetime to 1000 ms, sampling every 10 ms. -/
def w1 : expiry.ExpiryWindow := { expiry_ms := some 1000#u64, period_ms := some 10#u32 }

/-- Lifetime to 2000 ms, sampling every 5 ms. -/
def w2 : expiry.ExpiryWindow := { expiry_ms := some 2000#u64, period_ms := some 5#u32 }

/-- An active peer-dependent subscriber with caller key 1. -/
def h1 : holders.SubscriberHolder :=
  { client_id := 7#u32, caller_key := 1#u64, uses_peer := true, remote_forwarding := true,
    status := .Active, window := w1, last_sample_ms := none }

/-- A second peer-dependent subscriber with caller key 2. -/
def h2 : holders.SubscriberHolder :=
  { client_id := 8#u32, caller_key := 2#u64, uses_peer := true, remote_forwarding := true,
    status := .Pending, window := w2, last_sample_ms := some 1#u64 }

theorem h1_agree : HolderAgree p0 key h1 := ⟨by decide, by decide⟩
theorem h2_agree : HolderAgree p0 key h2 := ⟨by decide, by decide⟩

/-- A capacity-2 table holding `h1` and one empty cell. -/
def t1 : holders.HolderTable 2#usize :=
  { slots := Array.make 2#usize [{ holder := some h1 }, { holder := none }] }

theorem t1_agree : TableAgree p0 key t1 := by
  intro s hs h hh
  change s ∈ [some h1, none] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · cases hh; exact h1_agree
  · cases hh

/-- The Rust topic policy of `p0`. -/
def tp0 : relay.TopicPolicy := { version := .V4, remote := true, indefinite := true }

theorem tp0_matches : PolicyMatches tp0 p0 := ⟨rfl, by decide, rfl⟩

/-- The spec state holding `h1` at time 0. -/
def s1 : State := { holders := [absHolder key h1] }

/-- The Rust state holding `t1` at time 0. -/
def r1 : state.SubscriptionState 2#usize :=
  { parts :=
    { now_ms := 0#u64, holders := t1, remote_status := .Off, established := none,
      promised := { expiry_ms := none, period_ms := none }, episode := 0#u64,
      next_attempt_id := 0#u64, current_start := none, active_stop := none,
      stop_debt := { unresolved := false, pending_stop_count := 0#u32, latest_confirmed := false },
      next_stop_cmd := 0#u64, failed := false, remote_pending := false, sequence := 0#u64,
      peer_sequence := none } }

theorem r1_refines : Refines p0 key r1 s1 :=
  { now := rfl, holders := rfl, agree := t1_agree, remoteStatus := rfl, established := rfl,
    promised := rfl, episode := rfl, next := rfl, starts := rfl, stops := rfl, unresolved := rfl,
    pending := rfl, confirmed := by simp [State.lastStopConfirmed, s1]; rfl, nextCmd := rfl,
    failed := rfl, remotePending := rfl, seq := rfl, peerSeq := rfl }

/-- `s1` with a residual lease that outlives `h1`: the state in which an expiry stop is owed. -/
def s1Lease : State := { s1 with leases := [⟨0, { expiry := some 3000 }, none⟩] }

theorem r1_refines_lease : Refines p0 key r1 s1Lease :=
  { now := rfl, holders := rfl, agree := t1_agree, remoteStatus := rfl, established := rfl,
    promised := rfl, episode := rfl, next := rfl, starts := rfl, stops := rfl, unresolved := rfl,
    pending := rfl, confirmed := by simp [State.lastStopConfirmed, s1Lease, s1]; rfl, nextCmd := rfl,
    failed := rfl, remotePending := rfl, seq := rfl, peerSeq := rfl }

/-- At 1500 ms the stop is owed, and ageing first loses it. This is why the caller asks
`is_expiry_stop_due` before `age`. -/
theorem expiry_stop_owed_only_before_age :
    expiryStopDue p0 s1Lease 1500 = true ∧
      expiryStopDue p0 (ageAll p0 s1Lease 1500) 1500 = false := by decide

/-- The spec state sampled at 5 ms: only `h1`. -/
def sSample : State := { holders := [absHolder key h1], now := 5 }

/-- A live Subscribe attempt, wire id 3. -/
def a1 : state.RemoteAttempt :=
  { wire_id := 3#u64, generation := 0#u64, command := .Subscribe, retry_due_ms := 300000#u64,
    options := w1, lifecycle := .Live, transport_sequence := 0#u64,
    request_deadline_ms := 300000#u64 }

/-- The spec state whose only call is `a1`. -/
def sCall : State := { calls := [absCall a1] }

/-- The v4 service and RPC deadlines of `p0`. -/
def timing0 : state.AttemptTiming := { timeout_ms := 300000#u64, rpc_deadline_ms := 300000#u64 }

/-- Topic `//b/1/1/8000`, described by `topic1`. -/
def u1 : Uri := ⟨"b", 1, 1, 1, 32768⟩

/-- Authority names by canonical key: `a`, `b`, then one fresh name per key. -/
def authorityOf : Std.U64 → String := fun k =>
  if k.val = 1 then "a" else if k.val = 2 then "b" else hostOf k.val

theorem authorityOf_inj : Function.Injective authorityOf := by
  have ha : ∀ n, hostOf n ≠ "a" := fun n h => by
    have := congrArg String.toList h
    simp [hostOf, List.replicate_succ] at this
  have hb : ∀ n, hostOf n ≠ "b" := fun n h => by
    have := congrArg String.toList h
    simp [hostOf, List.replicate_succ] at this
  intro x y h
  have hv : x.val = y.val := by
    simp only [authorityOf] at h
    split at h <;> split at h <;> (try split at h) <;> (try split at h) <;>
      first
        | omega
        | exact hostOf_inj h
        | exact absurd h (by decide)
        | exact absurd h (ha _)
        | exact absurd h (hb _)
        | exact absurd h.symm (ha _)
        | exact absurd h.symm (hb _)
  scalar_tac

def topic1 : relay.TopicAddress :=
  { authority := .Named, authority_key := 2#u64, service := 1#u16, instance_id := 1#u16,
    major := 1#u8, resource := 32768#u16 }

theorem topic1_matches : TopicMatches topic1 u1 :=
  ⟨by decide, rfl, rfl, rfl, rfl⟩

def check1 : relay.TopicCheckRequest := { version := .V4, topic := topic1 }

/-- A v4 Subscribe from local instance 1 to peer instance 2 for `topic`, TTL 1000 ms. -/
def reqFor (topic : relay.TopicAddress) : relay.RelayRequest :=
  { version := .V4, kind := .Subscribe, local_authority := .Named, local_authority_key := 1#u64,
    source_instance := 1#u16, sink_instance := 2#u16, topic, window := w1, ttl_ms := 1000#u64 }

def req1 : relay.RelayRequest := reqFor topic1

/-- The relay `try_build` returns for `reqFor topic`. -/
def relayFor (topic : relay.TopicAddress) : relay.SubscriptionRelay :=
  { relay_version := .V4, command := .Subscribe, local_instance := 1#u16, remote_instance := 2#u16,
    topic, request_ttl_ms := UScalar.cast .U32 1000#u64, payload_window := w1 }

/-- `topic1` at service 9 and at service 10. -/
def topic9 : relay.TopicAddress := { topic1 with service := 9#u16 }
def topic10 : relay.TopicAddress := { topic1 with service := 10#u16 }

theorem req1_accepted :
    relay.SubscriptionRelay.impl.try_build req1 = ok (.Ok (relayFor topic1)) := by
  simp [relay.SubscriptionRelay.impl.try_build, relay.AuthorityClass.impl.is_named,
    relay.is_concrete_instance, relay.TopicCheckRequest.impl.validate,
    relay.AuthorityClass.impl.is_valid_host, relay.AuthorityClass.impl.is_wildcard,
    relay.AuthorityClass.impl.is_local, relay.is_valid_ttl, relay.MAX_RELAY_TTL_MS,
    relay.RelayKind.impl.admits_window, relay.MAX_TIMESTAMP_MS, lift, req1, reqFor, relayFor,
    topic1, w1]

/-- Two valid topics that differ only in their service give relays with different topics, and
field 1 of the payload encodes distinct schema fields. -/
theorem services_9_and_10_stay_distinct :
    relay.SubscriptionRelay.impl.try_build (reqFor topic9) = ok (.Ok (relayFor topic9)) ∧
    relay.SubscriptionRelay.impl.try_build (reqFor topic10) = ok (.Ok (relayFor topic10)) ∧
    (relayFor topic9).topic ≠ (relayFor topic10).topic ∧
    UPProtocol.Basics.Field.message 1 (absTopic authorityOf (relayFor topic9).topic).fields ≠
      UPProtocol.Basics.Field.message 1 (absTopic authorityOf (relayFor topic10).topic).fields := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · simp [relay.SubscriptionRelay.impl.try_build, relay.AuthorityClass.impl.is_named,
      relay.is_concrete_instance, relay.TopicCheckRequest.impl.validate,
      relay.AuthorityClass.impl.is_valid_host, relay.AuthorityClass.impl.is_wildcard,
      relay.AuthorityClass.impl.is_local, relay.is_valid_ttl, relay.MAX_RELAY_TTL_MS,
      relay.RelayKind.impl.admits_window, relay.MAX_TIMESTAMP_MS, lift, reqFor, relayFor,
      topic1, topic9, w1]
  · simp [relay.SubscriptionRelay.impl.try_build, relay.AuthorityClass.impl.is_named,
      relay.is_concrete_instance, relay.TopicCheckRequest.impl.validate,
      relay.AuthorityClass.impl.is_valid_host, relay.AuthorityClass.impl.is_wildcard,
      relay.AuthorityClass.impl.is_local, relay.is_valid_ttl, relay.MAX_RELAY_TTL_MS,
      relay.RelayKind.impl.admits_window, relay.MAX_TIMESTAMP_MS, lift, reqFor, relayFor,
      topic1, topic10, w1]
  · intro h
    exact absurd (congrArg (·.service.val) h) (by decide)

/-- `req1` between two instances numbered 1. It is accepted for two authorities and refused for
one, and the keys alone decide. -/
theorem same_instance_decided_by_keys :
    relay.SubscriptionRelay.impl.try_build { req1 with sink_instance := 1#u16 } =
      ok (.Ok { relayFor topic1 with remote_instance := 1#u16 }) ∧
    relay.SubscriptionRelay.impl.try_build
      { req1 with sink_instance := 1#u16, local_authority_key := 2#u64 } =
      ok (.Err .SharedInstance) := by
  constructor
  · simp [relay.SubscriptionRelay.impl.try_build, relay.AuthorityClass.impl.is_named,
      relay.is_concrete_instance, relay.TopicCheckRequest.impl.validate,
      relay.AuthorityClass.impl.is_valid_host, relay.AuthorityClass.impl.is_wildcard,
      relay.AuthorityClass.impl.is_local, relay.is_valid_ttl, relay.MAX_RELAY_TTL_MS,
      relay.RelayKind.impl.admits_window, relay.MAX_TIMESTAMP_MS, lift, req1, reqFor, relayFor,
      topic1, w1]
  · simp [relay.SubscriptionRelay.impl.try_build, relay.AuthorityClass.impl.is_named,
      relay.is_concrete_instance, relay.TopicCheckRequest.impl.validate,
      relay.AuthorityClass.impl.is_valid_host, relay.AuthorityClass.impl.is_wildcard,
      relay.AuthorityClass.impl.is_local, req1, reqFor, topic1, w1]

/-- A live call from membership episode zero, restored into episode seven. -/
def p1CrossEpisodeStart : state.StateParts 2#usize :=
  { r1.parts with
    episode := 7#u64, current_start := some a1, next_attempt_id := 4#u64,
    sequence := 1#u64 }

def aStop0 : state.RemoteAttempt := { a1 with command := .Unsubscribe }

def p1CrossEpisodeStop : state.StateParts 2#usize :=
  { p1CrossEpisodeStart with current_start := none, active_stop := some aStop0 }

def p1SameEpisodeStart : state.StateParts 2#usize :=
  { p1CrossEpisodeStart with episode := 0#u64 }

theorem cross_episode_start_returns_parts :
    state.SubscriptionState.impl.from_parts p1CrossEpisodeStart =
      ok (.Err { refusal := .StartSlotEpisode, parts := p1CrossEpisodeStart }) := by
  simp [state.SubscriptionState.impl.from_parts, state.SubscriptionState.impl.validate_parts,
    p1CrossEpisodeStart, r1, a1]

theorem cross_episode_stop_returns_parts :
    state.SubscriptionState.impl.from_parts p1CrossEpisodeStop =
      ok (.Err { refusal := .StopSlotEpisode, parts := p1CrossEpisodeStop }) := by
  simp [state.SubscriptionState.impl.from_parts, state.SubscriptionState.impl.validate_parts,
    p1CrossEpisodeStop, p1CrossEpisodeStart, r1, aStop0, a1]

theorem same_episode_start_is_live :
    state.SubscriptionState.impl.from_parts p1SameEpisodeStart =
      ok (.Ok { parts := p1SameEpisodeStart }) ∧
    state.SubscriptionState.impl.live_start { parts := p1SameEpisodeStart } = ok (some a1) := by
  have demand : holders.HolderTable.impl.has_peer_demand t1 = ok true := by
    rw [holders.HolderTable.impl.has_peer_demand, any_slot_eq]; rfl
  simp [state.SubscriptionState.impl.from_parts, state.SubscriptionState.impl.validate_parts,
    state.SubscriptionState.impl.live_start, state.SubscriptionState.impl.is_live_start,
    p1SameEpisodeStart, p1CrossEpisodeStart, r1, a1, core.option.Option.is_some, demand]

/-! ## Witnesses -/

theorem ExpiryWindow_unbounded_w : type_of% (ExpiryWindow_unbounded_spec) :=
  ExpiryWindow_unbounded_spec

theorem ExpiryWindow_is_alive_w : type_of% (ExpiryWindow_is_alive_spec w1 999#u64) :=
  ExpiryWindow_is_alive_spec w1 999#u64

theorem ExpiryWindow_covers_w : type_of% (ExpiryWindow_covers_spec w1 w2) :=
  ExpiryWindow_covers_spec w1 w2

theorem ExpiryWindow_merge_w : type_of% (ExpiryWindow_merge_spec w1 w2 (absHolder key h2) rfl) :=
  ExpiryWindow_merge_spec w1 w2 (absHolder key h2) rfl

theorem StopDebt_cleared_w : type_of% StopDebt_cleared_spec :=
  StopDebt_cleared_spec

theorem RelayVersion_major_w : type_of% (RelayVersion_major_spec .V4) :=
  RelayVersion_major_spec .V4

theorem RelayKind_method_resource_w : type_of% (RelayKind_method_resource_spec .Subscribe) :=
  RelayKind_method_resource_spec .Subscribe

theorem RelayKind_admits_window_w : type_of% (RelayKind_admits_window_spec .Subscribe w1) :=
  RelayKind_admits_window_spec .Subscribe w1

theorem AuthorityClass_is_valid_host_w : type_of% (AuthorityClass_is_valid_host_spec "a") :=
  AuthorityClass_is_valid_host_spec "a"

theorem AuthorityClass_is_local_w : type_of% (AuthorityClass_is_local_spec "") :=
  AuthorityClass_is_local_spec ""

theorem AuthorityClass_is_wildcard_w : type_of% (AuthorityClass_is_wildcard_spec "*") :=
  AuthorityClass_is_wildcard_spec "*"

theorem AuthorityClass_is_named_w : type_of% (AuthorityClass_is_named_spec "a") :=
  AuthorityClass_is_named_spec "a"

theorem TopicCheckRequest_is_valid_w : type_of% (TopicCheckRequest_is_valid_spec check1 u1 topic1_matches) :=
  TopicCheckRequest_is_valid_spec check1 u1 topic1_matches

theorem TopicCheckRequest_validate_w : type_of% (TopicCheckRequest_validate_spec check1 u1 topic1_matches) :=
  TopicCheckRequest_validate_spec check1 u1 topic1_matches

theorem is_valid_ttl_w : type_of% (is_valid_ttl_spec 1000#u64) :=
  is_valid_ttl_spec 1000#u64

theorem SubscriptionRelay_try_build_w : type_of% (SubscriptionRelay_try_build_spec authorityOf authorityOf_inj req1 "a" u1 rfl rfl (by decide) topic1_matches) :=
  SubscriptionRelay_try_build_spec authorityOf authorityOf_inj req1 "a" u1 rfl rfl (by decide) topic1_matches

theorem SubscriptionRelay_build_w : type_of% (SubscriptionRelay_build_spec authorityOf authorityOf_inj req1 "a" u1 rfl rfl (by decide) topic1_matches) :=
  SubscriptionRelay_build_spec authorityOf authorityOf_inj req1 "a" u1 rfl rfl (by decide) topic1_matches

theorem SubscriptionRelay_version_w : type_of% (SubscriptionRelay_version_spec (relayFor topic1)) :=
  SubscriptionRelay_version_spec (relayFor topic1)

theorem SubscriptionRelay_kind_w : type_of% (SubscriptionRelay_kind_spec (relayFor topic1)) :=
  SubscriptionRelay_kind_spec (relayFor topic1)

theorem SubscriptionRelay_source_instance_w : type_of% (SubscriptionRelay_source_instance_spec (relayFor topic1)) :=
  SubscriptionRelay_source_instance_spec (relayFor topic1)

theorem SubscriptionRelay_sink_instance_w : type_of% (SubscriptionRelay_sink_instance_spec (relayFor topic1)) :=
  SubscriptionRelay_sink_instance_spec (relayFor topic1)

theorem SubscriptionRelay_topic_w : type_of% (SubscriptionRelay_topic_spec authorityOf authorityOf_inj req1 "a" u1 rfl rfl (by decide) topic1_matches (relayFor topic1) req1_accepted) :=
  SubscriptionRelay_topic_spec authorityOf authorityOf_inj req1 "a" u1 rfl rfl (by decide) topic1_matches (relayFor topic1) req1_accepted

theorem SubscriptionRelay_major_version_w : type_of% (SubscriptionRelay_major_version_spec (relayFor topic1)) :=
  SubscriptionRelay_major_version_spec (relayFor topic1)

theorem SubscriptionRelay_sink_resource_w : type_of% (SubscriptionRelay_sink_resource_spec (relayFor topic1)) :=
  SubscriptionRelay_sink_resource_spec (relayFor topic1)

theorem SubscriptionRelay_ttl_ms_w : type_of% (SubscriptionRelay_ttl_ms_spec (relayFor topic1)) :=
  SubscriptionRelay_ttl_ms_spec (relayFor topic1)

theorem SubscriptionRelay_window_w : type_of% (SubscriptionRelay_window_spec (relayFor topic1)) :=
  SubscriptionRelay_window_spec (relayFor topic1)

theorem TopicRelation_code_w : type_of% (TopicRelation_code_spec .Active .V4) :=
  TopicRelation_code_spec .Active .V4

theorem TopicRelation_from_code_w : type_of% (TopicRelation_from_code_spec .V3 none) :=
  TopicRelation_from_code_spec .V3 none

theorem TopicRelation_try_from_code_w : type_of% (TopicRelation_try_from_code_spec .V4 none) :=
  TopicRelation_try_from_code_spec .V4 none

theorem SubscriberHolder_is_sample_due_w : type_of% (SubscriberHolder_is_sample_due_spec p0 key sSample h1 .V4 5#u64 h1_agree rfl rfl rfl) :=
  SubscriberHolder_is_sample_due_spec p0 key sSample h1 .V4 5#u64 h1_agree rfl rfl rfl

theorem HolderTable_new_w : type_of% (HolderTable_new_spec (H := 2#usize) key) :=
  HolderTable_new_spec (H := 2#usize) key

theorem HolderTable_default_w : type_of% (HolderTable_default_spec (H := 2#usize) key) :=
  HolderTable_default_spec (H := 2#usize) key

theorem HolderTable_len_w : type_of% (HolderTable_len_spec key t1) :=
  HolderTable_len_spec key t1

theorem HolderTable_is_empty_w : type_of% (HolderTable_is_empty_spec key t1) :=
  HolderTable_is_empty_spec key t1

theorem HolderTable_read_status_w : type_of% (HolderTable_read_status_spec p0 s1 key key_inj t1 1#u64 rfl (by decide)) :=
  HolderTable_read_status_spec p0 s1 key key_inj t1 1#u64 rfl (by decide)

theorem HolderTable_has_peer_demand_w : type_of% (HolderTable_has_peer_demand_spec p0 s1 key t1 rfl t1_agree) :=
  HolderTable_has_peer_demand_spec p0 s1 key t1 rfl t1_agree

theorem HolderTable_has_alive_holder_w : type_of% (HolderTable_has_alive_holder_spec key t1 999#u64) :=
  HolderTable_has_alive_holder_spec key t1 999#u64

theorem HolderTable_aggregate_peer_demand_w : type_of% (HolderTable_aggregate_peer_demand_spec p0 s1 key t1 tp0 rfl t1_agree tp0_matches) :=
  HolderTable_aggregate_peer_demand_spec p0 s1 key t1 tp0 rfl t1_agree tp0_matches

theorem HolderTable_covers_peer_demand_w : type_of% (HolderTable_covers_peer_demand_spec p0 s1 key t1 5#u64 w2 rfl t1_agree) :=
  HolderTable_covers_peer_demand_spec p0 s1 key t1 5#u64 w2 rfl t1_agree

theorem HolderTable_is_leave_stop_due_w : type_of% (HolderTable_is_leave_stop_due_spec p0 s1Lease key key_inj t1 tp0 1#u64 .ResidualLease rfl t1_agree tp0_matches (by decide)) :=
  HolderTable_is_leave_stop_due_spec p0 s1Lease key key_inj t1 tp0 1#u64 .ResidualLease rfl t1_agree tp0_matches (by decide)

theorem HolderTable_upsert_w : type_of% (HolderTable_upsert_spec p0 key key_inj t1 h2 t1_agree h2_agree) :=
  HolderTable_upsert_spec p0 key key_inj t1 h2 t1_agree h2_agree

theorem HolderTable_remove_w : type_of% (HolderTable_remove_spec p0 key key_inj t1 1#u64 t1_agree) :=
  HolderTable_remove_spec p0 key key_inj t1 1#u64 t1_agree

theorem HolderTable_expire_w : type_of% (HolderTable_expire_spec key t1 2000#u64) :=
  HolderTable_expire_spec key t1 2000#u64

theorem HolderTable_set_peer_status_w : type_of% (HolderTable_set_peer_status_spec p0 key t1 .Pending t1_agree) :=
  HolderTable_set_peer_status_spec p0 key t1 .Pending t1_agree

theorem HolderTable_row_w : type_of% (HolderTable_row_spec t1 0#usize) :=
  HolderTable_row_spec t1 0#usize

theorem RemoteAttempt_attempt_id_w : type_of% (RemoteAttempt_attempt_id_obs a1) :=
  RemoteAttempt_attempt_id_obs a1

theorem RemoteAttempt_episode_w : type_of% (RemoteAttempt_episode_obs a1) :=
  RemoteAttempt_episode_obs a1

theorem RemoteAttempt_kind_w : type_of% (RemoteAttempt_kind_obs a1) :=
  RemoteAttempt_kind_obs a1

theorem RemoteAttempt_due_ms_w : type_of% (RemoteAttempt_due_ms_obs a1) :=
  RemoteAttempt_due_ms_obs a1

theorem RemoteAttempt_window_w : type_of% (RemoteAttempt_window_obs a1) :=
  RemoteAttempt_window_obs a1

theorem RemoteAttempt_phase_w : type_of% (RemoteAttempt_phase_obs a1) :=
  RemoteAttempt_phase_obs a1

theorem RemoteAttempt_sequence_w : type_of% (RemoteAttempt_sequence_obs a1) :=
  RemoteAttempt_sequence_obs a1

theorem RemoteAttempt_rpc_due_ms_w : type_of% (RemoteAttempt_rpc_due_ms_obs a1) :=
  RemoteAttempt_rpc_due_ms_obs a1

theorem RemoteAttempt_time_out_w : type_of% (RemoteAttempt_time_out_spec p0 a1 .V4 300000#u64 3#u64 rfl) :=
  RemoteAttempt_time_out_spec p0 a1 .V4 300000#u64 3#u64 rfl

theorem RemoteAttempt_queue_w : type_of% (RemoteAttempt_queue_spec p0 a1 3#u64 sCall rfl) :=
  RemoteAttempt_queue_spec p0 a1 3#u64 sCall rfl

theorem RemoteAttempt_supersede_w : type_of% (RemoteAttempt_supersede_spec a1) :=
  RemoteAttempt_supersede_spec a1

theorem ResetCaller_from_caller_type_w : type_of% (ResetCaller_from_caller_type_spec 0#u16) :=
  ResetCaller_from_caller_type_spec 0#u16

theorem SubscriptionState_new_w : type_of% (SubscriptionState_new_spec (H := 2#usize) p0 key 0#u64) :=
  SubscriptionState_new_spec (H := 2#usize) p0 key 0#u64

theorem SubscriptionState_validate_parts_w : type_of% (SubscriptionState_validate_parts_spec p1SameEpisodeStart) :=
  SubscriptionState_validate_parts_spec p1SameEpisodeStart

theorem SubscriptionState_from_parts_w : type_of% (SubscriptionState_from_parts_spec p1SameEpisodeStart) :=
  SubscriptionState_from_parts_spec p1SameEpisodeStart

theorem SubscriptionState_into_parts_w : type_of% (SubscriptionState_into_parts_spec r1) :=
  SubscriptionState_into_parts_spec r1

theorem SubscriptionState_now_ms_w : type_of% (SubscriptionState_now_ms_obs r1_refines) :=
  SubscriptionState_now_ms_obs r1_refines

theorem SubscriptionState_holders_w : type_of% (SubscriptionState_holders_obs r1_refines) :=
  SubscriptionState_holders_obs r1_refines

theorem SubscriptionState_remote_status_w : type_of% (SubscriptionState_remote_status_obs r1_refines) :=
  SubscriptionState_remote_status_obs r1_refines

theorem SubscriptionState_established_w : type_of% (SubscriptionState_established_obs r1_refines) :=
  SubscriptionState_established_obs r1_refines

theorem SubscriptionState_promised_w : type_of% (SubscriptionState_promised_obs r1_refines) :=
  SubscriptionState_promised_obs r1_refines

theorem SubscriptionState_episode_w : type_of% (SubscriptionState_episode_obs r1_refines) :=
  SubscriptionState_episode_obs r1_refines

theorem SubscriptionState_next_attempt_id_w : type_of% (SubscriptionState_next_attempt_id_obs r1_refines) :=
  SubscriptionState_next_attempt_id_obs r1_refines

theorem SubscriptionState_current_start_w : type_of% (SubscriptionState_current_start_obs r1_refines) :=
  SubscriptionState_current_start_obs r1_refines

theorem SubscriptionState_active_stop_w : type_of% (SubscriptionState_active_stop_obs r1_refines) :=
  SubscriptionState_active_stop_obs r1_refines

theorem SubscriptionState_stop_debt_w : type_of% (SubscriptionState_stop_debt_obs r1_refines) :=
  SubscriptionState_stop_debt_obs r1_refines

theorem SubscriptionState_next_stop_cmd_w : type_of% (SubscriptionState_next_stop_cmd_obs r1_refines) :=
  SubscriptionState_next_stop_cmd_obs r1_refines

theorem SubscriptionState_failed_w : type_of% (SubscriptionState_failed_obs r1_refines) :=
  SubscriptionState_failed_obs r1_refines

theorem SubscriptionState_remote_pending_w : type_of% (SubscriptionState_remote_pending_obs r1_refines) :=
  SubscriptionState_remote_pending_obs r1_refines

theorem SubscriptionState_sequence_w : type_of% (SubscriptionState_sequence_obs r1_refines) :=
  SubscriptionState_sequence_obs r1_refines

theorem SubscriptionState_peer_sequence_w : type_of% (SubscriptionState_peer_sequence_obs r1_refines) :=
  SubscriptionState_peer_sequence_obs r1_refines

theorem SubscriptionState_live_start_w : type_of% (SubscriptionState_live_start_spec p0 key r1 s1 r1_refines) :=
  SubscriptionState_live_start_spec p0 key r1 s1 r1_refines

theorem SubscriptionState_has_stop_debt_w : type_of% (SubscriptionState_has_stop_debt_spec p0 key r1 s1 r1_refines) :=
  SubscriptionState_has_stop_debt_spec p0 key r1 s1 r1_refines

theorem SubscriptionState_needs_remote_start_w : type_of% (SubscriptionState_needs_remote_start_spec p0 key r1 s1 r1_refines tp0 tp0_matches t1 t1_agree) :=
  SubscriptionState_needs_remote_start_spec p0 key r1 s1 r1_refines tp0 tp0_matches t1 t1_agree

theorem SubscriptionState_is_attempt_required_w : type_of% (SubscriptionState_is_attempt_required_spec p0 key r1 s1 r1_refines a1) :=
  SubscriptionState_is_attempt_required_spec p0 key r1 s1 r1_refines a1

theorem SubscriptionState_plan_attempt_w : type_of% (SubscriptionState_plan_attempt_spec p0 key r1 s1 r1_refines .Subscribe timing0 w1 rfl rfl) :=
  SubscriptionState_plan_attempt_spec p0 key r1 s1 r1_refines .Subscribe timing0 w1 rfl rfl

theorem SubscriptionState_is_leave_stop_due_w : type_of% (SubscriptionState_is_leave_stop_due_refines p0 key key_inj r1 s1Lease r1_refines_lease tp0 tp0_matches 1#u64 true (by decide)) :=
  SubscriptionState_is_leave_stop_due_refines p0 key key_inj r1 s1Lease r1_refines_lease tp0 tp0_matches 1#u64 true (by decide)

theorem SubscriptionState_is_leave_stop_due_direct_w : type_of% (SubscriptionState_is_leave_stop_due_leaveKey LastHolder.policy LastHolder.callerUri LastHolder.callerUri_inj LastHolder.rustMixed LastHolder.mixed LastHolder.rustMixed_refines LastHolder.rustPolicy LastHolder.rustPolicy_matches 2#u64 true (by decide) (by decide) (by decide)) :=
  SubscriptionState_is_leave_stop_due_leaveKey LastHolder.policy LastHolder.callerUri LastHolder.callerUri_inj LastHolder.rustMixed LastHolder.mixed LastHolder.rustMixed_refines LastHolder.rustPolicy LastHolder.rustPolicy_matches 2#u64 true (by decide) (by decide) (by decide)

theorem SubscriptionState_is_expiry_stop_due_w : type_of% (SubscriptionState_is_expiry_stop_due_spec p0 key r1 s1Lease r1_refines_lease tp0 tp0_matches 1500#u64 true rfl) :=
  SubscriptionState_is_expiry_stop_due_spec p0 key r1 s1Lease r1_refines_lease tp0 tp0_matches 1500#u64 true rfl

theorem SubscriptionState_age_w : type_of% (SubscriptionState_age_spec p0 key r1 s1 r1_refines 5#u64) :=
  SubscriptionState_age_spec p0 key r1 s1 r1_refines 5#u64

theorem SubscriptionState_apply_fanout_w : type_of% (SubscriptionState_apply_fanout_spec p0 key r1 s1 r1_refines .Active w1 3) :=
  SubscriptionState_apply_fanout_spec p0 key r1 s1 r1_refines .Active w1 3

theorem SubscriptionState_fire_timer_w : type_of% (SubscriptionState_fire_timer_spec p0 key r1 s1 r1_refines .V4 rfl 3#u64) :=
  SubscriptionState_fire_timer_spec p0 key r1 s1 r1_refines .V4 rfl 3#u64

theorem SubscriptionState_queue_retry_w : type_of% (SubscriptionState_queue_retry_spec p0 key r1 s1 r1_refines 3#u64) :=
  SubscriptionState_queue_retry_spec p0 key r1 s1 r1_refines 3#u64

theorem SubscriptionState_reset_w : type_of% (SubscriptionState_reset_spec p0 key r1 s1 r1_refines 0#u16) :=
  SubscriptionState_reset_spec p0 key r1 s1 r1_refines 0#u16

/-! ## Equality and `Clone` witnesses -/

/-- A capacity-2 table holding the same row `h1` as `t1` in slot 1 (gap in slot 0). -/
def t1Gap : holders.HolderTable 2#usize :=
  { slots := Array.make 2#usize [{ holder := none }, { holder := some h1 }] }

def partsErr1 : state.StatePartsError 2#usize :=
  { refusal := .StartSlotEpisode, parts := p1CrossEpisodeStart }

theorem HolderTable_eq_gap_invariant :
    holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq t1 t1Gap = ok true := by
  rw [HolderTable_eq]
  rfl

theorem same_instant_spec_w : type_of% (same_instant_spec (some 1#u64) none) :=
  same_instant_spec (some 1#u64) none
theorem same_period_spec_w : type_of% (same_period_spec (some 10#u32) (some 5#u32)) :=
  same_period_spec (some 10#u32) (some 5#u32)
theorem same_window_spec_w : type_of% (same_window_spec (some w1) (some w2)) :=
  same_window_spec (some w1) (some w2)
theorem same_attempt_spec_w : type_of% (same_attempt_spec (some a1) none) :=
  same_attempt_spec (some a1) none
theorem next_filled_spec_w : type_of% (next_filled_spec t1Gap.slots 0#usize (by decide)) :=
  next_filled_spec t1Gap.slots 0#usize (by decide)
theorem tableRows_absHolders_w : type_of% (tableRows_absHolders key (a := t1) (b := t1Gap) rfl) :=
  tableRows_absHolders key (a := t1) (b := t1Gap) rfl

theorem ExpiryWindow_clone_w : type_of% (ExpiryWindow_clone w1) := ExpiryWindow_clone w1
theorem StopDebt_clone_w : type_of% (StopDebt_clone r1.parts.stop_debt) := StopDebt_clone r1.parts.stop_debt
theorem SubscriberHolder_clone_w : type_of% (SubscriberHolder_clone h1) := SubscriberHolder_clone h1
theorem TableFull_clone_w : type_of% (TableFull_clone ()) := TableFull_clone ()
theorem HolderSlot_clone_w : type_of% (HolderSlot_clone { holder := some h1 }) := HolderSlot_clone { holder := some h1 }
theorem SlotTest_clone_w : type_of% (SlotTest_clone .Peer) := SlotTest_clone .Peer
theorem SlotEdit_clone_w : type_of% (SlotEdit_clone (.Drop 1#u64)) := SlotEdit_clone (.Drop 1#u64)
theorem RelayVersion_clone_w : type_of% (RelayVersion_clone .V4) := RelayVersion_clone .V4
theorem TopicRelation_clone_w : type_of% (TopicRelation_clone .Active) := TopicRelation_clone .Active
theorem RelayKind_clone_w : type_of% (RelayKind_clone .Subscribe) := RelayKind_clone .Subscribe
theorem AuthorityClass_clone_w : type_of% (AuthorityClass_clone .Named) := AuthorityClass_clone .Named
theorem TopicAddress_clone_w : type_of% (TopicAddress_clone topic1) := TopicAddress_clone topic1
theorem TopicCheckRequest_clone_w : type_of% (TopicCheckRequest_clone check1) := TopicCheckRequest_clone check1
theorem TopicPolicy_clone_w : type_of% (TopicPolicy_clone tp0) := TopicPolicy_clone tp0
theorem RelayRequest_clone_w : type_of% (RelayRequest_clone req1) := RelayRequest_clone req1
theorem TopicError_clone_w : type_of% (TopicError_clone .ZeroInstance) := TopicError_clone .ZeroInstance
theorem RelayError_clone_w : type_of% (RelayError_clone .ZeroTtl) := RelayError_clone .ZeroTtl
theorem StatusCodeError_clone_w : type_of% (StatusCodeError_clone .Missing) := StatusCodeError_clone .Missing
theorem AttemptPhase_clone_w : type_of% (AttemptPhase_clone .Live) := AttemptPhase_clone .Live
theorem AttemptTiming_clone_w : type_of% (AttemptTiming_clone timing0) := AttemptTiming_clone timing0
theorem StateRefusal_clone_w : type_of% (StateRefusal_clone .StartSlotKind) := StateRefusal_clone .StartSlotKind
theorem ResetCaller_clone_w : type_of% (ResetCaller_clone .Service) := ResetCaller_clone .Service
theorem ResetError_clone_w : type_of% (ResetError_clone .PermissionDenied) := ResetError_clone .PermissionDenied

theorem RelayVersion_eq_w : type_of% (RelayVersion_eq .V3 .V4) := RelayVersion_eq .V3 .V4
theorem TopicRelation_eq_w : type_of% (TopicRelation_eq .Off .Active) := TopicRelation_eq .Off .Active
theorem RelayKind_eq_w : type_of% (RelayKind_eq .Subscribe .Unsubscribe) := RelayKind_eq .Subscribe .Unsubscribe
theorem AuthorityClass_eq_w : type_of% (AuthorityClass_eq .Named .Local) := AuthorityClass_eq .Named .Local
theorem TopicError_eq_w : type_of% (TopicError_eq .ZeroInstance .MethodResource) := TopicError_eq .ZeroInstance .MethodResource
theorem RelayError_eq_w : type_of% (RelayError_eq .ZeroTtl (.Topic .ZeroInstance)) := RelayError_eq .ZeroTtl (.Topic .ZeroInstance)
theorem StatusCodeError_eq_w : type_of% (StatusCodeError_eq .Missing .Unknown) := StatusCodeError_eq .Missing .Unknown
theorem AttemptPhase_eq_w : type_of% (AttemptPhase_eq .Live .Queued) := AttemptPhase_eq .Live .Queued
theorem StateRefusal_eq_w : type_of% (StateRefusal_eq .StartSlotKind .StopSlotKind) := StateRefusal_eq .StartSlotKind .StopSlotKind
theorem ResetCaller_eq_w : type_of% (ResetCaller_eq .Service .Other) := ResetCaller_eq .Service .Other
theorem ResetError_eq_w : type_of% (ResetError_eq .PermissionDenied .EpisodeExhausted) := ResetError_eq .PermissionDenied .EpisodeExhausted
theorem TableFull_eq_w : type_of% (TableFull_eq () ()) := TableFull_eq () ()
theorem ExpiryWindow_eq_w : type_of% (ExpiryWindow_eq w1 w2) := ExpiryWindow_eq w1 w2
theorem StopDebt_eq_w : type_of% (StopDebt_eq r1.parts.stop_debt r1.parts.stop_debt) := StopDebt_eq r1.parts.stop_debt r1.parts.stop_debt
theorem SubscriberHolder_eq_w : type_of% (SubscriberHolder_eq h1 h2) := SubscriberHolder_eq h1 h2
theorem HolderTable_eq_w : type_of% (HolderTable_eq t1 t1Gap) := HolderTable_eq t1 t1Gap
theorem TopicAddress_eq_w : type_of% (TopicAddress_eq topic9 topic10) := TopicAddress_eq topic9 topic10
theorem TopicCheckRequest_eq_w : type_of% (TopicCheckRequest_eq check1 check1) := TopicCheckRequest_eq check1 check1
theorem TopicPolicy_eq_w : type_of% (TopicPolicy_eq tp0 tp0) := TopicPolicy_eq tp0 tp0
theorem RelayRequest_eq_w : type_of% (RelayRequest_eq req1 (reqFor topic9)) := RelayRequest_eq req1 (reqFor topic9)
theorem SubscriptionRelay_eq_w : type_of% (SubscriptionRelay_eq (relayFor topic9) (relayFor topic10)) := SubscriptionRelay_eq (relayFor topic9) (relayFor topic10)
theorem AttemptTiming_eq_w : type_of% (AttemptTiming_eq timing0 timing0) := AttemptTiming_eq timing0 timing0
theorem RemoteAttempt_eq_w : type_of% (RemoteAttempt_eq a1 aStop0) := RemoteAttempt_eq a1 aStop0
theorem StateParts_eq_w : type_of% (StateParts_eq r1.parts p1SameEpisodeStart) := StateParts_eq r1.parts p1SameEpisodeStart
theorem StatePartsError_eq_w : type_of% (StatePartsError_eq partsErr1 partsErr1) := StatePartsError_eq partsErr1 partsErr1
theorem SubscriptionState_eq_w : type_of% (SubscriptionState_eq r1 { parts := { r1.parts with holders := t1Gap } }) := SubscriptionState_eq r1 { parts := { r1.parts with holders := t1Gap } }

theorem RelayVersion_ne_w : type_of% (RelayVersion_ne .V3 .V4) := RelayVersion_ne .V3 .V4
theorem TopicRelation_ne_w : type_of% (TopicRelation_ne .Off .Active) := TopicRelation_ne .Off .Active
theorem RelayKind_ne_w : type_of% (RelayKind_ne .Subscribe .Unsubscribe) := RelayKind_ne .Subscribe .Unsubscribe
theorem AuthorityClass_ne_w : type_of% (AuthorityClass_ne .Named .Local) := AuthorityClass_ne .Named .Local
theorem TopicError_ne_w : type_of% (TopicError_ne .ZeroInstance .MethodResource) := TopicError_ne .ZeroInstance .MethodResource
theorem RelayError_ne_w : type_of% (RelayError_ne .ZeroTtl (.Topic .ZeroInstance)) := RelayError_ne .ZeroTtl (.Topic .ZeroInstance)
theorem StatusCodeError_ne_w : type_of% (StatusCodeError_ne .Missing .Unknown) := StatusCodeError_ne .Missing .Unknown
theorem AttemptPhase_ne_w : type_of% (AttemptPhase_ne .Live .Queued) := AttemptPhase_ne .Live .Queued
theorem StateRefusal_ne_w : type_of% (StateRefusal_ne .StartSlotKind .StopSlotKind) := StateRefusal_ne .StartSlotKind .StopSlotKind
theorem ResetCaller_ne_w : type_of% (ResetCaller_ne .Service .Other) := ResetCaller_ne .Service .Other
theorem ResetError_ne_w : type_of% (ResetError_ne .PermissionDenied .EpisodeExhausted) := ResetError_ne .PermissionDenied .EpisodeExhausted
theorem TableFull_ne_w : type_of% (TableFull_ne () ()) := TableFull_ne () ()
theorem ExpiryWindow_ne_w : type_of% (ExpiryWindow_ne w1 w2) := ExpiryWindow_ne w1 w2
theorem StopDebt_ne_w : type_of% (StopDebt_ne r1.parts.stop_debt r1.parts.stop_debt) := StopDebt_ne r1.parts.stop_debt r1.parts.stop_debt
theorem SubscriberHolder_ne_w : type_of% (SubscriberHolder_ne h1 h2) := SubscriberHolder_ne h1 h2
theorem HolderTable_ne_w : type_of% (HolderTable_ne t1 t1Gap) := HolderTable_ne t1 t1Gap
theorem TopicAddress_ne_w : type_of% (TopicAddress_ne topic9 topic10) := TopicAddress_ne topic9 topic10
theorem TopicCheckRequest_ne_w : type_of% (TopicCheckRequest_ne check1 check1) := TopicCheckRequest_ne check1 check1
theorem TopicPolicy_ne_w : type_of% (TopicPolicy_ne tp0 tp0) := TopicPolicy_ne tp0 tp0
theorem RelayRequest_ne_w : type_of% (RelayRequest_ne req1 (reqFor topic9)) := RelayRequest_ne req1 (reqFor topic9)
theorem SubscriptionRelay_ne_w : type_of% (SubscriptionRelay_ne (relayFor topic9) (relayFor topic10)) := SubscriptionRelay_ne (relayFor topic9) (relayFor topic10)
theorem AttemptTiming_ne_w : type_of% (AttemptTiming_ne timing0 timing0) := AttemptTiming_ne timing0 timing0
theorem RemoteAttempt_ne_w : type_of% (RemoteAttempt_ne a1 aStop0) := RemoteAttempt_ne a1 aStop0
theorem StateParts_ne_w : type_of% (StateParts_ne r1.parts p1SameEpisodeStart) := StateParts_ne r1.parts p1SameEpisodeStart
theorem StatePartsError_ne_w : type_of% (StatePartsError_ne partsErr1 partsErr1) := StatePartsError_ne partsErr1 partsErr1
theorem SubscriptionState_ne_w : type_of% (SubscriptionState_ne r1 { parts := { r1.parts with holders := t1Gap } }) := SubscriptionState_ne r1 { parts := { r1.parts with holders := t1Gap } }

end UpSubscriptionCore.Witness
