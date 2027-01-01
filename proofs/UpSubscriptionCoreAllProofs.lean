-- SPDX-License-Identifier: Apache-2.0
import UpSubscriptionCore.Equality
import UpSubscriptionCore.LastHolder
import UpSubscriptionCore.Relay
import UpSubscriptionCore.State
import UpSubscriptionCore.Witness

/-!
# `up-subscription-core`: release root of the refinement proofs

Imports every proof module: `Common` (abstractions, slot-array lemmas), `Expiry`, `Relay`
(wire-neutral relay descriptors and status code points), `Holders` (the holder table, proved
for every capacity `H`), `State` (attempts and the subscription state machine), `Equality`
(the extracted `PartialEq` and `Clone` instances) and `Witness` (concrete non-vacuity witnesses
for every public operation).

The specification is `up-spec-lean4` `v0.12.1` (`ef16835a8a83b422f54e35fefe436079d826e693`),
where `Subscription.fields` produces wire-format-neutral `UPProtocol.Basics.Field` lists and
field 1 carries `.message 1 u.fields`.
-/

/-! ## `lake comparator` solution bindings (`proofs/comparator.json`)

Each theorem below discharges the identically named frozen statement in
`proofs/contract/UpSubscriptionContract.lean` directly from the proved modules, without
importing `UpSubscriptionContract` or introducing any `sorry` into `UpSubscriptionCoreAllProofs`. -/
namespace UpSubscriptionContract

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Execution UPProtocol.Execution.Subscription
open UpSubscriptionCore

section Expiry

theorem expiry_window_unbounded_refines :
    ∃ w, expiry.ExpiryWindow.impl.unbounded = ok w ∧ absOptions w = ({} : Options) :=
  ExpiryWindow_unbounded_spec

theorem expiry_window_is_alive_refines (w : expiry.ExpiryWindow) (now_ms : Std.U64) :
    expiry.ExpiryWindow.impl.is_alive w now_ms = ok (alive now_ms.val (absOptions w)) :=
  ExpiryWindow_is_alive_spec w now_ms

theorem expiry_window_covers_refines (shared desired : expiry.ExpiryWindow) :
    expiry.ExpiryWindow.impl.covers shared desired =
      ok (covers (absOptions shared) (absOptions desired)) :=
  ExpiryWindow_covers_spec shared desired

theorem expiry_window_merge_refines (first second : expiry.ExpiryWindow) (h : Holder)
    (hh : h.options = absOptions second) :
    ∃ out,
      expiry.ExpiryWindow.impl.merge first second = ok out ∧
      absOptions out = mergeOptions (absOptions first) h :=
  ExpiryWindow_merge_spec first second h hh

theorem stop_debt_cleared_refines :
    ∃ d, expiry.StopDebt.impl.cleared = ok d ∧
      d = { unresolved := false, pending_stop_count := 0#u32, latest_confirmed := false } ∧
      d.unresolved = ({} : State).unresolved ∧
      d.pending_stop_count.val = ({} : State).pendingStops.length ∧
      d.latest_confirmed = ({} : State).lastStopConfirmed :=
  StopDebt_cleared_spec

end Expiry

section RelayAndStatus

theorem relay_version_major_refines (v : relay.RelayVersion) :
    ∃ m, relay.RelayVersion.impl.major v = ok m ∧
      m.val = (if absVersion v == .v3 then (3 : UInt8) else 4).toNat :=
  RelayVersion_major_spec v

theorem relay_kind_method_resource_refines (k : relay.RelayKind) :
    ∃ r, relay.RelayKind.impl.method_resource k = ok r ∧
      r.val = (if absKind k == .start then (1 : UInt16) else 2).toNat :=
  RelayKind_method_resource_spec k

theorem relay_kind_admits_window_refines (k : relay.RelayKind) (w : expiry.ExpiryWindow) :
    relay.RelayKind.impl.admits_window k w = ok ((absOptions w).validFor (absKind k)) :=
  RelayKind_admits_window_spec k w

theorem topic_relation_code_refines (r : relay.TopicRelation) (v : relay.RelayVersion) :
    ∃ t, relay.TopicRelation.impl.code r v = ok t ∧
      t.val = tag (absVersion v) (absRelation r) :=
  TopicRelation_code_spec r v

theorem topic_relation_from_code_refines (v : relay.RelayVersion) (field : Option Std.U64) :
    ∃ out,
      relay.TopicRelation.impl.from_code v field = ok out ∧
      out.map absRelation = decode (absVersion v) (field.map (·.val)) :=
  TopicRelation_from_code_spec v field

theorem topic_relation_try_from_code_refines (v : relay.RelayVersion) (field : Option Std.U64) :
    ∃ out, relay.TopicRelation.impl.try_from_code v field = ok out ∧
      match out with
      | .Ok r => decode (absVersion v) (field.map (·.val)) = some (absRelation r)
      | .Err .Missing =>
          decode (absVersion v) (field.map (·.val)) = none ∧ field = none ∧ v = .V4
      | .Err .Unknown =>
          decode (absVersion v) (field.map (·.val)) = none ∧ field.isSome :=
  TopicRelation_try_from_code_spec v field

theorem default_relay_ttl_ms_refines :
    validTTL relay.DEFAULT_RELAY_TTL_MS.val = true ∧
      relay.DEFAULT_RELAY_TTL_MS.val = 300000 :=
  DEFAULT_RELAY_TTL_MS_spec

theorem is_valid_ttl_refines (ttl : Std.U64) :
    relay.is_valid_ttl ttl = ok (validTTL ttl.val) :=
  is_valid_ttl_spec ttl

theorem topic_check_is_valid_refines (req : relay.TopicCheckRequest) (u : Uri)
    (ht : TopicMatches req.topic u) :
    relay.TopicCheckRequest.impl.is_valid req = ok (validTopic (absVersion req.version) u) :=
  TopicCheckRequest_is_valid_spec req u ht

theorem topic_check_validate_refines (req : relay.TopicCheckRequest) (u : Uri)
    (ht : TopicMatches req.topic u) :
    ∃ res, relay.TopicCheckRequest.impl.validate req = ok res ∧
      match res with
      | .Ok _ => validTopic (absVersion req.version) u = true
      | .Err e => validTopic (absVersion req.version) u = false ∧
          TopicBroken (absVersion req.version) u e :=
  TopicCheckRequest_validate_spec req u ht

theorem subscription_relay_try_build_refines (hostOf : Std.U64 → String)
    (hinj : Function.Injective hostOf) (req : relay.RelayRequest) (host : String) (u : Uri)
    (hhost : hostOf req.local_authority_key = host)
    (hpeer : hostOf req.topic.authority_key = u.host)
    (hloc : req.local_authority = classify host)
    (htopic : TopicMatches req.topic u) :
    let srcU16 : UInt16 := UInt16.ofNat req.source_instance.val
    let dstU16 : UInt16 := UInt16.ofNat req.sink_instance.val
    let v := absVersion req.version
    let k := absKind req.kind
    let major : UInt8 := if v == .v3 then 3 else 4
    ∃ out,
      relay.SubscriptionRelay.impl.try_build req = ok out ∧
      match out, Subscription.relay v host srcU16 dstU16 u k (absOptions req.window) req.ttl_ms.val with
      | .Err e, none => RelayBroken v host req.source_instance.val req.sink_instance.val u k
          (absOptions req.window) req.ttl_ms.val e
      | .Ok r, some sr =>
        r.relay_version = req.version ∧ r.command = req.kind ∧
        sr.source = ⟨host, 0, srcU16, major, 0⟩ ∧
        sr.sink = ⟨u.host, 0, dstU16, major, if k == .start then 1 else 2⟩ ∧
        r.local_instance.val = sr.source.instanceId.toNat ∧
        r.remote_instance.val = sr.sink.instanceId.toNat ∧
        r.request_ttl_ms.val = sr.ttl ∧
        absTopic hostOf r.topic = u ∧
        sr.body.head? = some (UPProtocol.Basics.Field.message 1 (absTopic hostOf r.topic).fields) ∧
        sr.body = fields v (absTopic hostOf r.topic) k (absOptions r.payload_window)
      | _, _ => False :=
  SubscriptionRelay_try_build_spec hostOf hinj req host u hhost hpeer hloc htopic

theorem subscription_relay_build_refines (hostOf : Std.U64 → String)
    (hinj : Function.Injective hostOf) (req : relay.RelayRequest) (host : String) (u : Uri)
    (hhost : hostOf req.local_authority_key = host)
    (hpeer : hostOf req.topic.authority_key = u.host)
    (hloc : req.local_authority = classify host)
    (htopic : TopicMatches req.topic u) :
    let srcU16 : UInt16 := UInt16.ofNat req.source_instance.val
    let dstU16 : UInt16 := UInt16.ofNat req.sink_instance.val
    let v := absVersion req.version
    let k := absKind req.kind
    let major : UInt8 := if v == .v3 then 3 else 4
    ∃ out,
      relay.SubscriptionRelay.impl.build req = ok out ∧
      match out, Subscription.relay v host srcU16 dstU16 u k (absOptions req.window) req.ttl_ms.val with
      | none, none => True
      | some r, some sr =>
        r.relay_version = req.version ∧ r.command = req.kind ∧
        sr.source = ⟨host, 0, srcU16, major, 0⟩ ∧
        sr.sink = ⟨u.host, 0, dstU16, major, if k == .start then 1 else 2⟩ ∧
        r.local_instance.val = sr.source.instanceId.toNat ∧
        r.remote_instance.val = sr.sink.instanceId.toNat ∧
        r.request_ttl_ms.val = sr.ttl ∧
        absTopic hostOf r.topic = u ∧
        sr.body.head? = some (UPProtocol.Basics.Field.message 1 (absTopic hostOf r.topic).fields) ∧
        sr.body = fields v (absTopic hostOf r.topic) k (absOptions r.payload_window)
      | _, _ => False :=
  SubscriptionRelay_build_spec hostOf hinj req host u hhost hpeer hloc htopic

theorem subscription_relay_try_build_never_loops (req : relay.RelayRequest)
    (hkey : req.local_authority_key = req.topic.authority_key)
    (hinst : req.source_instance = req.sink_instance) (r : relay.SubscriptionRelay) :
    relay.SubscriptionRelay.impl.try_build req ≠ ok (.Ok r) :=
  SubscriptionRelay_try_build_never_loops req hkey hinst r

theorem subscription_relay_topic_refines (hostOf : Std.U64 → String)
    (hinj : Function.Injective hostOf) (req : relay.RelayRequest) (host : String) (u : Uri)
    (hhost : hostOf req.local_authority_key = host)
    (hpeer : hostOf req.topic.authority_key = u.host)
    (hloc : req.local_authority = classify host)
    (htopic : TopicMatches req.topic u) (r : relay.SubscriptionRelay)
    (hr : relay.SubscriptionRelay.impl.try_build req = ok (.Ok r)) :
    ∃ t sr, relay.SubscriptionRelay.impl.topic r = ok t ∧
      Subscription.relay (absVersion req.version) host (UInt16.ofNat req.source_instance.val)
        (UInt16.ofNat req.sink_instance.val) u (absKind req.kind) (absOptions req.window)
        req.ttl_ms.val = some sr ∧
      t = req.topic ∧ absTopic hostOf t = u ∧
      sr.body.head? = some (UPProtocol.Basics.Field.message 1 (absTopic hostOf t).fields) :=
  SubscriptionRelay_topic_spec hostOf hinj req host u hhost hpeer hloc htopic r hr

end RelayAndStatus

section Holders

theorem subscriber_holder_is_sample_due_refines (p : Policy) (uriOf : Std.U64 → Uri) (s : State)
    (h : holders.SubscriberHolder) (version : relay.RelayVersion) (now_ms : Std.U64)
    (hagree : HolderAgree p uriOf h) (hv : absVersion version = p.version)
    (hrows : s.holders = [absHolder uriOf h]) (hnow : s.now = now_ms.val) :
    ∃ b,
      holders.SubscriberHolder.impl.is_sample_due h version now_ms = ok b ∧
      (sample p s).log = s.log ++ (if b then [Output.sampled h.client_id.val] else []) ∧
      (sample p s).holders =
        [if b then { absHolder uriOf h with last := some now_ms.val } else absHolder uriOf h] :=
  SubscriberHolder_is_sample_due_spec p uriOf s h version now_ms hagree hv hrows hnow

theorem holder_table_new_refines {H : Std.Usize} (uriOf : Std.U64 → Uri) :
    ∃ t, holders.HolderTable.impl.new H = ok t ∧ absHolders uriOf t = [] ∧
      ∀ p, TableAgree p uriOf t :=
  HolderTable_new_spec uriOf

theorem holder_table_len_refines {H : Std.Usize} (uriOf : Std.U64 → Uri)
    (table : holders.HolderTable H) :
    ∃ n, holders.HolderTable.impl.len table = ok n ∧ n.val = (absHolders uriOf table).length :=
  HolderTable_len_spec uriOf table

theorem holder_table_is_empty_refines {H : Std.Usize} (uriOf : Std.U64 → Uri)
    (table : holders.HolderTable H) :
    holders.HolderTable.impl.is_empty table = ok (absHolders uriOf table).isEmpty :=
  HolderTable_is_empty_spec uriOf table

theorem holder_table_read_status_refines {H : Std.Usize} (p : Policy) (s : State)
    (uriOf : Std.U64 → Uri) (hinj : Function.Injective uriOf) (table : holders.HolderTable H)
    (key : Std.U64) (hs : s.holders = absHolders uriOf table)
    (hnorm : p.normalizeUri (uriOf key) = uriOf key) :
    ∃ r, holders.HolderTable.impl.read_status table key = ok r ∧
      absRelation r = s.readUri p (uriOf key) :=
  HolderTable_read_status_spec p s uriOf hinj table key hs hnorm

theorem holder_table_has_peer_demand_refines {H : Std.Usize} (p : Policy) (s : State)
    (uriOf : Std.U64 → Uri) (table : holders.HolderTable H)
    (hs : s.holders = absHolders uriOf table) (hagree : TableAgree p uriOf table) :
    holders.HolderTable.impl.has_peer_demand table = ok (!(s.demand p).isEmpty) :=
  HolderTable_has_peer_demand_spec p s uriOf table hs hagree

theorem holder_table_has_alive_holder_refines {H : Std.Usize} (uriOf : Std.U64 → Uri)
    (table : holders.HolderTable H) (now_ms : Std.U64) :
    holders.HolderTable.impl.has_alive_holder table now_ms =
      ok (!((absHolders uriOf table).filter (alive now_ms.val ·.options)).isEmpty) :=
  HolderTable_has_alive_holder_spec uriOf table now_ms

theorem holder_table_aggregate_peer_demand_refines {H : Std.Usize} (p : Policy) (s : State)
    (uriOf : Std.U64 → Uri) (table : holders.HolderTable H) (policy : relay.TopicPolicy)
    (hs : s.holders = absHolders uriOf table) (hagree : TableAgree p uriOf table)
    (hp : PolicyMatches policy p) :
    ∃ w,
      holders.HolderTable.impl.aggregate_peer_demand table policy = ok w ∧
      absOptions w = aggregate p (s.demand p) :=
  HolderTable_aggregate_peer_demand_spec p s uriOf table policy hs hagree hp

theorem holder_table_covers_peer_demand_refines {H : Std.Usize} (p : Policy) (s : State)
    (uriOf : Std.U64 → Uri) (table : holders.HolderTable H) (now_ms : Std.U64)
    (shared : expiry.ExpiryWindow) (hs : s.holders = absHolders uriOf table)
    (hagree : TableAgree p uriOf table) :
    holders.HolderTable.impl.covers_peer_demand table now_ms shared =
      ok (alive now_ms.val (absOptions shared) &&
        (s.demand p).all fun h => covers (absOptions shared) h.options) :=
  HolderTable_covers_peer_demand_spec p s uriOf table now_ms shared hs hagree

theorem holder_table_upsert_refines {H : Std.Usize} (p : Policy) (uriOf : Std.U64 → Uri)
    (hinj : Function.Injective uriOf) (table : holders.HolderTable H)
    (incoming : holders.SubscriberHolder) (hagree : TableAgree p uriOf table)
    (hin : HolderAgree p uriOf incoming) :
    let others := (absHolders uriOf table).filter (·.uri != uriOf incoming.caller_key)
    ∃ res t',
      holders.HolderTable.impl.upsert table incoming = ok (res, t') ∧
      TableAgree p uriOf t' ∧
      match res with
      | .Ok () => others.length < H.val ∧ absHolders uriOf t' = absHolder uriOf incoming :: others
      | .Err () => H.val ≤ others.length ∧ t' = table :=
  HolderTable_upsert_spec p uriOf hinj table incoming hagree hin

theorem holder_table_remove_refines {H : Std.Usize} (p : Policy) (uriOf : Std.U64 → Uri)
    (hinj : Function.Injective uriOf) (table : holders.HolderTable H) (key : Std.U64)
    (hagree : TableAgree p uriOf table) :
    ∃ removed t',
      holders.HolderTable.impl.remove table key = ok (removed, t') ∧
      absHolders uriOf t' = (absHolders uriOf table).filter (·.uri != uriOf key) ∧
      removed.map (absHolder uriOf) = (absHolders uriOf table).find? (·.uri == uriOf key) ∧
      TableAgree p uriOf t' :=
  HolderTable_remove_spec p uriOf hinj table key hagree

theorem holder_table_expire_refines {H : Std.Usize} (uriOf : Std.U64 → Uri)
    (table : holders.HolderTable H) (now_ms : Std.U64) :
    ∃ t',
      holders.HolderTable.impl.expire table now_ms = ok t' ∧
      absHolders uriOf t' = (absHolders uriOf table).filter (alive now_ms.val ·.options) ∧
      (∀ p, TableAgree p uriOf table → TableAgree p uriOf t') :=
  HolderTable_expire_spec uriOf table now_ms

theorem holder_table_set_peer_status_refines {H : Std.Usize} (p : Policy) (uriOf : Std.U64 → Uri)
    (table : holders.HolderTable H) (r : relay.TopicRelation) (hagree : TableAgree p uriOf table) :
    ∃ t',
      holders.HolderTable.impl.set_peer_status table r = ok t' ∧
      absHolders uriOf t' =
        (absHolders uriOf table).map
          (fun h => { h with status := if p.usesPeer h.uri then absRelation r else h.status }) ∧
      TableAgree p uriOf t' :=
  HolderTable_set_peer_status_spec p uriOf table r hagree

theorem holder_table_row_refines {H : Std.Usize} (table : holders.HolderTable H)
    (index : Std.Usize) :
    holders.HolderTable.impl.row table index = ok ((cells table)[index.val]?.join) :=
  HolderTable_row_spec table index

theorem holder_table_eq_refines {H : Std.Usize} (a b : holders.HolderTable H) :
    holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq a b =
      ok (decide (tableRows a = tableRows b)) :=
  HolderTable_eq a b

end Holders

section SubscriptionState

theorem remote_attempt_time_out_refines (p : Policy) (a : state.RemoteAttempt)
    (version : relay.RelayVersion) (now_ms target_id : Std.U64)
    (hv : absVersion version = p.version) :
    ∃ a', state.RemoteAttempt.impl.time_out a version now_ms target_id = ok a' ∧
      absCall a' = timeout p now_ms.val target_id.val (absCall a) :=
  RemoteAttempt_time_out_spec p a version now_ms target_id hv

theorem remote_attempt_queue_refines (p : Policy) (a : state.RemoteAttempt) (target_id : Std.U64)
    (s : State) (hs : s.calls = [absCall a]) :
    ∃ a', state.RemoteAttempt.impl.queue a target_id = ok a' ∧
      (step p s (.queue target_id.val)).calls = [absCall a'] :=
  RemoteAttempt_queue_spec p a target_id s hs

theorem remote_attempt_supersede_refines (a : state.RemoteAttempt) :
    ∃ a', state.RemoteAttempt.impl.supersede a = ok a' ∧
      absCall a' = Subscription.supersede (absCall a) :=
  RemoteAttempt_supersede_spec a

theorem reset_caller_from_caller_type_refines (code : Std.U16) :
    state.ResetCaller.impl.from_caller_type code =
      ok (if code.val = 0 then .Service else .Other) :=
  ResetCaller_from_caller_type_spec code

theorem subscription_state_new_refines {H : Std.Usize} (p : Policy) (uriOf : Std.U64 → Uri)
    (now_ms : Std.U64) :
    ∃ r, state.SubscriptionState.impl.new H now_ms = ok r ∧
      Refines p uriOf r { now := now_ms.val } :=
  SubscriptionState_new_spec p uriOf now_ms

theorem subscription_state_validate_parts_refines {H : Std.Usize} (parts : state.StateParts H) :
    ∃ res, state.SubscriptionState.impl.validate_parts parts = ok res ∧
      match res with
      | .Ok _ => PartsValid parts
      | .Err e => ¬ PartsValid parts ∧ PartsBroken parts e :=
  SubscriptionState_validate_parts_spec parts

theorem subscription_state_from_parts_refines {H : Std.Usize} (parts : state.StateParts H) :
    ∃ res check, state.SubscriptionState.impl.from_parts parts = ok res ∧
      state.SubscriptionState.impl.validate_parts parts = ok check ∧
      match res, check with
      | .Ok r, .Ok _ => r.parts = parts ∧ PartsValid r.parts
      | .Err e, .Err refusal => e.parts = parts ∧ e.refusal = refusal ∧
          ¬ PartsValid parts ∧ PartsBroken parts refusal
      | _, _ => False :=
  SubscriptionState_from_parts_spec parts

theorem subscription_state_into_parts_refines {H : Std.Usize} (r : state.SubscriptionState H) :
    state.SubscriptionState.impl.into_parts r = ok r.parts :=
  SubscriptionState_into_parts_spec r

theorem subscription_state_live_start_refines {H : Std.Usize} (p : Policy) (uriOf : Std.U64 → Uri)
    (r : state.SubscriptionState H) (s : State) (h : Refines p uriOf r s) :
    ∃ o, state.SubscriptionState.impl.live_start r = ok o ∧ o.map absCall = currentStart s :=
  SubscriptionState_live_start_spec p uriOf r s h

theorem subscription_state_has_stop_debt_refines {H : Std.Usize} (p : Policy)
    (uriOf : Std.U64 → Uri) (r : state.SubscriptionState H) (s : State) (h : Refines p uriOf r s) :
    state.SubscriptionState.impl.has_stop_debt r = ok s.debt :=
  SubscriptionState_has_stop_debt_spec p uriOf r s h

theorem subscription_state_needs_remote_start_refines {H : Std.Usize} (p : Policy)
    (uriOf : Std.U64 → Uri) (r : state.SubscriptionState H) (s : State) (h : Refines p uriOf r s)
    (policy : relay.TopicPolicy) (hp : PolicyMatches policy p)
    (incoming : holders.HolderTable H) (hin : TableAgree p uriOf incoming) :
    state.SubscriptionState.impl.needs_remote_start r policy incoming =
      ok (needsStart p s ((absHolders uriOf incoming).filter fun x => p.usesPeer x.uri)) :=
  SubscriptionState_needs_remote_start_spec p uriOf r s h policy hp incoming hin

theorem subscription_state_is_attempt_required_refines {H : Std.Usize} (p : Policy)
    (uriOf : Std.U64 → Uri) (r : state.SubscriptionState H) (s : State) (h : Refines p uriOf r s)
    (a : state.RemoteAttempt) :
    state.SubscriptionState.impl.is_attempt_required r a = ok (required p s (absCall a)) :=
  SubscriptionState_is_attempt_required_spec p uriOf r s h a

theorem subscription_state_plan_attempt_refines {H : Std.Usize} (p : Policy)
    (uriOf : Std.U64 → Uri) (r : state.SubscriptionState H) (s : State) (h : Refines p uriOf r s)
    (kind : relay.RelayKind) (timing : state.AttemptTiming) (w : expiry.ExpiryWindow)
    (ht : timing.timeout_ms.val = p.timeout) (hr : timing.rpc_deadline_ms.val = p.rpcDeadline) :
    ∃ out, state.SubscriptionState.impl.plan_attempt r kind timing w = ok out ∧
      (out = none ↔ r.parts.now_ms.val + timing.timeout_ms.val > U64.max ∨
        r.parts.now_ms.val + timing.rpc_deadline_ms.val > U64.max) ∧
      ∀ a, out = some a →
        absCall a = newCall p s (absKind kind) (absOptions w) :=
  SubscriptionState_plan_attempt_spec p uriOf r s h kind timing w ht hr

theorem subscription_state_is_leave_stop_due_refines {H : Std.Usize} (p : Policy)
    (uriOf : Std.U64 → Uri) (hinj : Function.Injective uriOf) (r : state.SubscriptionState H)
    (s : State) (h : Refines p uriOf r s) (policy : relay.TopicPolicy) (hp : PolicyMatches policy p)
    (key : Std.U64) (lease_alive : Bool)
    (hlease : lease_alive = s.leases.any (alive s.now ·.options)) :
    state.SubscriptionState.impl.is_leave_stop_due r policy key lease_alive =
      ok (if p.usesPeer (uriOf key) then
        stopDue p (((s.holders.find? (·.uri == uriOf key)).map Holder.status).getD .off)
          (s.holders.find? (·.uri == uriOf key)).isSome
          (s.holders.filter (·.uri != uriOf key)).isEmpty
      else
        p.version == .v4 && p.remote && (s.holders.find? (·.uri == uriOf key)).isSome &&
          (s.holders.filter (·.uri != uriOf key)).isEmpty &&
          s.leases.any (alive s.now ·.options) &&
          !s.calls.any (fun c => c.kind == .stop && c.phase != .superseded)) :=
  SubscriptionState_is_leave_stop_due_refines p uriOf hinj r s h policy hp key lease_alive hlease

theorem subscription_state_is_leave_stop_due_leave_key {H : Std.Usize} (p : Policy)
    (uriOf : Std.U64 → Uri) (hinj : Function.Injective uriOf) (r : state.SubscriptionState H)
    (s : State) (h : Refines p uriOf r s) (policy : relay.TopicPolicy) (hp : PolicyMatches policy p)
    (key : Std.U64) (lease_alive : Bool)
    (hlease : lease_alive = s.leases.any (alive s.now ·.options))
    (htopic : validTopic p.version p.topic = true)
    (hends : (p.remote && !p.endpointsValid) = false) :
    ∃ due,
      state.SubscriptionState.impl.is_leave_stop_due r policy key lease_alive = ok due ∧
      leaveKey p s (some (uriOf key)) =
        (let t := retire p (persist p s (s.holders.filter (·.uri != uriOf key)) true)
         let u := if due then issue p t .stop {} else t
         { u with log := u.log ++ [.ok] }) :=
  SubscriptionState_is_leave_stop_due_leaveKey p uriOf hinj r s h policy hp key lease_alive hlease htopic hends

theorem last_holder_direct_residual_lease_regression :
    LastHolder.policy.remote = true ∧ LastHolder.policy.usesPeer LastHolder.direct = false ∧
    LastHolder.alone.holders = LastHolder.mixed.holders ∧
    LastHolder.observe LastHolder.alone = (1, true, false, false, 0, 0, true, false) ∧
    LastHolder.observe LastHolder.mixed = (1, true, true, true, 1, 2, true, true) ∧
    LastHolder.rustAlone.parts.holders = LastHolder.rustMixed.parts.holders ∧
    state.SubscriptionState.impl.is_leave_stop_due LastHolder.rustAlone LastHolder.rustPolicy 2#u64 false = ok false ∧
    state.SubscriptionState.impl.is_leave_stop_due LastHolder.rustMixed LastHolder.rustPolicy 2#u64 true = ok true :=
  ⟨LastHolder.alone_mixed_same_holders.1, LastHolder.alone_mixed_same_holders.2.1,
    LastHolder.alone_mixed_same_holders.2.2, LastHolder.observe_alone, LastHolder.observe_mixed,
    LastHolder.rust_alone_vs_mixed_leave_stop.1, LastHolder.rust_alone_vs_mixed_leave_stop.2.1,
    LastHolder.rust_alone_vs_mixed_leave_stop.2.2⟩

theorem subscription_state_is_expiry_stop_due_refines {H : Std.Usize} (p : Policy)
    (uriOf : Std.U64 → Uri) (r : state.SubscriptionState H) (s : State) (h : Refines p uriOf r s)
    (policy : relay.TopicPolicy) (hp : PolicyMatches policy p) (now_ms : Std.U64)
    (lease_alive : Bool) (hlease : lease_alive = s.leases.any (alive now_ms.val ·.options)) :
    state.SubscriptionState.impl.is_expiry_stop_due r policy now_ms lease_alive =
      ok (expiryStopDue p s now_ms.val) :=
  SubscriptionState_is_expiry_stop_due_spec p uriOf r s h policy hp now_ms lease_alive hlease

theorem subscription_state_age_refines {H : Std.Usize} (p : Policy) (uriOf : Std.U64 → Uri)
    (r : state.SubscriptionState H) (s : State) (h : Refines p uriOf r s) (target : Std.U64) :
    ∃ r', state.SubscriptionState.impl.age r target = ok r' ∧
      Refines p uriOf r' (ageAll p s (max target.val s.now)) ∧
      (expiryStopDue p s (max target.val s.now) = false →
        Refines p uriOf r' (step p s (.tick target.val))) :=
  SubscriptionState_age_spec p uriOf r s h target

theorem subscription_state_apply_fanout_refines {H : Std.Usize} (p : Policy)
    (uriOf : Std.U64 → Uri) (r : state.SubscriptionState H) (s : State) (h : Refines p uriOf r s)
    (rel : relay.TopicRelation) (granted : expiry.ExpiryWindow) (id : Nat) :
    ∃ r', state.SubscriptionState.impl.apply_fanout r rel granted = ok r' ∧
      Refines p uriOf r' (fanout p s (absRelation rel) (absOptions granted) id) :=
  SubscriptionState_apply_fanout_spec p uriOf r s h rel granted id

theorem subscription_state_fire_timer_refines {H : Std.Usize} (p : Policy) (uriOf : Std.U64 → Uri)
    (r : state.SubscriptionState H) (s : State) (h : Refines p uriOf r s)
    (version : relay.RelayVersion) (hv : absVersion version = p.version) (attempt_id : Std.U64) :
    ∃ r', state.SubscriptionState.impl.fire_timer r version attempt_id = ok r' ∧
      Refines p uriOf r' (step p s (.timer attempt_id.val)) :=
  SubscriptionState_fire_timer_spec p uriOf r s h version hv attempt_id

theorem subscription_state_queue_retry_refines {H : Std.Usize} (p : Policy)
    (uriOf : Std.U64 → Uri) (r : state.SubscriptionState H) (s : State) (h : Refines p uriOf r s)
    (attempt_id : Std.U64) :
    ∃ r', state.SubscriptionState.impl.queue_retry r attempt_id = ok r' ∧
      Refines p uriOf r' (step p s (.queue attempt_id.val)) :=
  SubscriptionState_queue_retry_spec p uriOf r s h attempt_id

theorem subscription_state_reset_refines {H : Std.Usize} (p : Policy) (uriOf : Std.U64 → Uri)
    (r : state.SubscriptionState H) (s : State) (h : Refines p uriOf r s) (code : Std.U16) :
    let caller : state.ResetCaller := if code.val = 0 then .Service else .Other
    ∃ res r', state.SubscriptionState.impl.reset r caller = ok (res, r') ∧
      match res with
      | .Ok () => Refines p uriOf r' (step p s (.reset (UInt16.ofNat code.val))) ∧
          r'.parts.episode.val = r.parts.episode.val + 1
      | .Err .PermissionDenied => code.val ≠ 0 ∧ r' = r ∧
          Refines p uriOf r' (step p s (.reset (UInt16.ofNat code.val)))
      | .Err .EpisodeExhausted => code.val = 0 ∧ r.parts.episode.val = U64.max ∧ r' = r :=
  SubscriptionState_reset_spec p uriOf r s h code

theorem subscription_state_new_preserves_valid {H : Std.Usize} (now_ms : Std.U64)
    (r : state.SubscriptionState H) (h : state.SubscriptionState.impl.new H now_ms = ok r) :
    PartsValid r.parts :=
  SubscriptionState_new_valid now_ms r h

theorem subscription_state_age_preserves_valid {H : Std.Usize} (r : state.SubscriptionState H)
    (target : Std.U64) (r' : state.SubscriptionState H) (v : PartsValid r.parts)
    (h : state.SubscriptionState.impl.age r target = ok r') : PartsValid r'.parts :=
  SubscriptionState_age_preserves_valid r target r' v h

theorem subscription_state_apply_fanout_preserves_valid {H : Std.Usize}
    (r : state.SubscriptionState H) (rel : relay.TopicRelation) (g : expiry.ExpiryWindow)
    (r' : state.SubscriptionState H) (v : PartsValid r.parts)
    (h : state.SubscriptionState.impl.apply_fanout r rel g = ok r') : PartsValid r'.parts :=
  SubscriptionState_apply_fanout_preserves_valid r rel g r' v h

theorem subscription_state_fire_timer_preserves_valid {H : Std.Usize}
    (r : state.SubscriptionState H) (ver : relay.RelayVersion) (id : Std.U64)
    (r' : state.SubscriptionState H) (v : PartsValid r.parts)
    (h : state.SubscriptionState.impl.fire_timer r ver id = ok r') : PartsValid r'.parts :=
  SubscriptionState_fire_timer_preserves_valid r ver id r' v h

theorem subscription_state_queue_retry_preserves_valid {H : Std.Usize}
    (r : state.SubscriptionState H) (id : Std.U64) (r' : state.SubscriptionState H)
    (v : PartsValid r.parts) (h : state.SubscriptionState.impl.queue_retry r id = ok r') :
    PartsValid r'.parts :=
  SubscriptionState_queue_retry_preserves_valid r id r' v h

theorem subscription_state_reset_preserves_valid {H : Std.Usize} (r : state.SubscriptionState H)
    (c : state.ResetCaller) (res : core.result.Result Unit state.ResetError)
    (r' : state.SubscriptionState H) (v : PartsValid r.parts)
    (h : state.SubscriptionState.impl.reset r c = ok (res, r')) : PartsValid r'.parts :=
  SubscriptionState_reset_preserves_valid r c res r' v h

theorem state_parts_eq_refines {H : Std.Usize} (a b : state.StateParts H) :
    state.StateParts.Insts.CoreCmpPartialEqStateParts.eq a b =
      ok (decide (partsView a = partsView b)) :=
  StateParts_eq a b

theorem subscription_state_eq_refines {H : Std.Usize} (a b : state.SubscriptionState H) :
    state.SubscriptionState.Insts.CoreCmpPartialEqSubscriptionState.eq a b =
      ok (decide (partsView a.parts = partsView b.parts)) :=
  SubscriptionState_eq a b

end SubscriptionState

end UpSubscriptionContract
