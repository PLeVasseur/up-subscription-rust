-- SPDX-License-Identifier: Apache-2.0
import UpSubscriptionCore.Equality
import UpSubscriptionCore.Relay

/-!
# Unconditional totality

For every public operation, `∃ y, f args = ok y` with no hypotheses at all: on every input
the extracted function returns, never panicking, overflowing or diverging. Refinement
theorems that assume `Refines` or `TableAgree` get their totality here, independently.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Execution UPProtocol.Execution.Subscription

namespace UpSubscriptionCore

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

/-! ## Witnesses for specs stated over spec values -/

/-- A host name in each authority class. -/
def hostOfClass : relay.AuthorityClass → String
  | .Local => ""
  | .Wildcard => "*"
  | .Named => "a"
  | .Invalid => "A"

theorem classify_hostOfClass (c : relay.AuthorityClass) : classify (hostOfClass c) = c := by
  cases c <;> decide

/-- A spec topic described by any Rust topic address. -/
def uriOfTopic (t : relay.TopicAddress) : Uri :=
  ⟨hostOfClass t.authority, UInt16.ofNat t.service.val, UInt16.ofNat t.instance_id.val,
    UInt8.ofNat t.major.val, UInt16.ofNat t.resource.val⟩

theorem topicMatches_uriOfTopic (t : relay.TopicAddress) : TopicMatches t (uriOfTopic t) := by
  have h1 : t.service.val < 2 ^ 16 := by scalar_tac
  have h2 : t.instance_id.val < 2 ^ 16 := by scalar_tac
  have h3 : t.major.val < 2 ^ 8 := by scalar_tac
  have h4 : t.resource.val < 2 ^ 16 := by scalar_tac
  exact ⟨(classify_hostOfClass _).symm, by simp [uriOfTopic, Nat.mod_eq_of_lt h1],
    by simp [uriOfTopic, Nat.mod_eq_of_lt h2], by simp [uriOfTopic, Nat.mod_eq_of_lt h3],
    by simp [uriOfTopic, Nat.mod_eq_of_lt h4]⟩

/-! ## `relay` -/

theorem AuthorityClass_is_valid_host_total (c : relay.AuthorityClass) :
    ∃ y, relay.AuthorityClass.impl.is_valid_host c = ok y := by cases c <;> simp [relay.AuthorityClass.impl.is_valid_host]

theorem AuthorityClass_is_local_total (c : relay.AuthorityClass) :
    ∃ y, relay.AuthorityClass.impl.is_local c = ok y := by cases c <;> simp [relay.AuthorityClass.impl.is_local]

theorem AuthorityClass_is_wildcard_total (c : relay.AuthorityClass) :
    ∃ y, relay.AuthorityClass.impl.is_wildcard c = ok y := by cases c <;> simp [relay.AuthorityClass.impl.is_wildcard]

theorem AuthorityClass_is_named_total (c : relay.AuthorityClass) :
    ∃ y, relay.AuthorityClass.impl.is_named c = ok y := by cases c <;> simp [relay.AuthorityClass.impl.is_named]

theorem TopicCheckRequest_is_valid_total (req : relay.TopicCheckRequest) :
    ∃ y, relay.TopicCheckRequest.impl.is_valid req = ok y :=
  ⟨_, TopicCheckRequest_is_valid_spec req _ (topicMatches_uriOfTopic req.topic)⟩

theorem TopicCheckRequest_validate_total (req : relay.TopicCheckRequest) :
    ∃ y, relay.TopicCheckRequest.impl.validate req = ok y := by
  obtain ⟨y, _, hy, _⟩ := TopicCheckRequest_validate_agrees req
  exact ⟨y, hy⟩

theorem SubscriptionRelay_try_build_total (req : relay.RelayRequest) :
    ∃ y, relay.SubscriptionRelay.impl.try_build req = ok y := by
  obtain ⟨b, hb⟩ := AuthorityClass_is_named_total req.local_authority
  obtain ⟨b1, hb1⟩ := AuthorityClass_is_named_total req.topic.authority
  obtain ⟨r, hr⟩ := TopicCheckRequest_validate_total { version := req.version, topic := req.topic }
  unfold relay.SubscriptionRelay.impl.try_build
  simp only [hb, hb1, hr, is_valid_ttl_spec, RelayKind_admits_window_spec, bind_ok,
    relay.is_concrete_instance]
  repeat' split
  all_goals simp [lift, expiry.ExpiryWindow.impl.unbounded]

theorem SubscriptionRelay_build_total (req : relay.RelayRequest) :
    ∃ y, relay.SubscriptionRelay.impl.build req = ok y := by
  obtain ⟨r, hr⟩ := SubscriptionRelay_try_build_total req
  rw [SubscriptionRelay_build_eq, hr]
  cases r <;> simp

/-! ## `holders` -/

theorem SubscriberHolder_is_sample_due_total (h : holders.SubscriberHolder)
    (v : relay.RelayVersion) (now : Std.U64) :
    ∃ y, holders.SubscriberHolder.impl.is_sample_due h v now = ok y := ⟨_, is_sample_due_eq h v now⟩

theorem ExpiryWindow_merge_total (a b : expiry.ExpiryWindow) :
    ∃ y, expiry.ExpiryWindow.impl.merge a b = ok y := by
  obtain ⟨y, hy, _⟩ := ExpiryWindow_merge_spec a b
    { client := 0, uri := ⟨"", 0, 0, 0, 0⟩, options := absOptions b } rfl
  exact ⟨y, hy⟩

theorem is_peer_total (o : Option holders.SubscriberHolder) : ∃ b, holders.is_peer o = ok b := by
  unfold holders.is_peer; split <;> (try split) <;> simp

theorem slot_covered_total (o : Option holders.SubscriberHolder) (w : expiry.ExpiryWindow) :
    ∃ b, holders.slot_covered o w = ok b := by
  unfold holders.slot_covered
  cases o with
  | none => simp
  | some h => by_cases hp : h.uses_peer <;> simp [hp, ExpiryWindow_covers_spec] <;> split <;> simp

theorem fold_peer_total (acc : Option expiry.ExpiryWindow) (o : Option holders.SubscriberHolder) :
    ∃ b, holders.fold_peer acc o = ok b := by
  unfold holders.fold_peer
  cases acc with
  | none => cases o with
    | none => simp
    | some h => by_cases hp : h.uses_peer <;> simp [hp]
  | some prev => cases o with
    | none => simp
    | some h =>
      obtain ⟨m, hm⟩ := ExpiryWindow_merge_total prev h.window
      by_cases hp : h.uses_peer <;> simp [hp, hm]

theorem drop_key_total (o : Option holders.SubscriberHolder) (k : Std.U64) :
    ∃ b, holders.drop_key o k = ok b := by
  unfold holders.drop_key; split <;> (try split) <;> (try split) <;> exact ⟨_, rfl⟩

theorem pick_key_total (acc o : Option holders.SubscriberHolder) (k : Std.U64) :
    ∃ b, holders.pick_key acc o k = ok b := by
  unfold holders.pick_key; split <;> (try split) <;> (try split) <;> exact ⟨_, rfl⟩

theorem is_other_total (o : Option holders.SubscriberHolder) (k : Std.U64) :
    ∃ b, holders.is_other o k = ok b := by
  unfold holders.is_other; split <;> (try split) <;> (try split) <;> exact ⟨_, rfl⟩

theorem map_peer_total (o : Option holders.SubscriberHolder) (r : relay.TopicRelation) :
    ∃ b, holders.map_peer o r = ok b := by
  unfold holders.map_peer; split <;> (try split) <;> (try split) <;> exact ⟨_, rfl⟩

theorem is_slot_stop_due_total (o : Option holders.SubscriberHolder) (p : relay.TopicPolicy)
    (last : Bool) : ∃ b, holders.is_slot_stop_due o p last = ok b := by
  unfold holders.is_slot_stop_due
  cases o with
  | none => simp
  | some h =>
    obtain ⟨c, k, u, f, st, w, l⟩ := h
    obtain ⟨v, rm, ind⟩ := p
    cases st <;> cases v <;> simp

theorem HolderTable_find_total {H : Std.Usize} (t : holders.HolderTable H) (k : Std.U64) :
    ∃ y, holders.HolderTable.impl.find t k = ok y := by
  have h := scan_loop (rowsOf t.slots) (rowsOf_length t.slots) (pickP k)
    (fun acc i => holders.HolderTable.impl.find_loop t k acc i)
    (fun acc i hi => find_loop_step t k acc i hi)
    (fun acc i hi => find_loop_done t k acc i hi) _ none 0#usize (by simp) rfl
  exact ⟨_, h⟩

theorem HolderTable_read_status_total {H : Std.Usize} (t : holders.HolderTable H) (k : Std.U64) :
    ∃ y, holders.HolderTable.impl.read_status t k = ok y := by
  obtain ⟨o, ho⟩ := HolderTable_find_total t k
  unfold holders.HolderTable.impl.read_status
  cases o <;> simp [ho]

theorem HolderTable_has_peer_demand_total {H : Std.Usize} (t : holders.HolderTable H) :
    ∃ y, holders.HolderTable.impl.has_peer_demand t = ok y :=
  ⟨_, by rw [holders.HolderTable.impl.has_peer_demand, any_slot_eq]⟩

theorem HolderTable_aggregate_peer_demand_total {H : Std.Usize} (t : holders.HolderTable H)
    (p : relay.TopicPolicy) :
    ∃ y, holders.HolderTable.impl.aggregate_peer_demand t p = ok y := by
  obtain ⟨o, ho, _⟩ := loop_inv (H := H)
    (fun acc i => holders.HolderTable.impl.aggregate_peer_demand_loop t acc i)
    (fun _ _ => True) (fun _ => True)
    (by
      intro acc i hi _
      obtain ⟨acc', hacc'⟩ := fold_peer_total acc ((rowsOf t.slots)[i.val]?.join)
      exact ⟨acc', aggregate_loop_step t acc acc' i hi hacc', trivial⟩)
    (fun acc i hi _ => ⟨acc, aggregate_loop_done t acc i hi, trivial⟩)
    _ none 0#usize (by simp) rfl trivial
  unfold holders.HolderTable.impl.aggregate_peer_demand
  simp only [ho, bind_ok]
  cases o with
  | none => exact ⟨_, rfl⟩
  | some w => by_cases hp : p.indefinite <;> simp [hp]

theorem HolderTable_covers_peer_demand_total {H : Std.Usize} (t : holders.HolderTable H) (now : Std.U64)
    (w : expiry.ExpiryWindow) : ∃ y, holders.HolderTable.impl.covers_peer_demand t now w = ok y := by
  simp [holders.HolderTable.impl.covers_peer_demand, ExpiryWindow_is_alive_spec, any_slot_eq]

theorem HolderTable_is_stop_due_total {H : Std.Usize} (t : holders.HolderTable H) (p : relay.TopicPolicy)
    (k : Std.U64) : ∃ y, holders.HolderTable.impl.is_stop_due t p k = ok y := by
  obtain ⟨o, ho⟩ := HolderTable_find_total t k
  obtain ⟨y, hy⟩ := is_slot_stop_due_total o p
    (decide ¬((rowsOf t.slots).any (slotHits · (.Other k))) = true)
  refine ⟨y, ?_⟩
  simp only [holders.HolderTable.impl.is_stop_due, any_slot_eq, ho, bind_ok]
  exact hy

theorem HolderTable_upsert_total {H : Std.Usize} (t : holders.HolderTable H) (h : holders.SubscriberHolder) :
    ∃ y, holders.HolderTable.impl.upsert t h = ok y := by
  obtain ⟨rows1, hrows1, _⟩ := put_slot_spec (Array.repeat H holders.EMPTY_SLOT) 0#usize (some h)
  obtain ⟨⟨t1, rows2, full⟩, hloop, _⟩ := loop_inv (H := H)
    (fun st i => holders.HolderTable.impl.upsert_loop t h.caller_key st.1 st.2.1 st.2.2 i)
    (fun _ _ => True) (fun _ => True)
    (by
      rintro ⟨rows, full, next⟩ i hi _
      cases hk : editP (.Drop h.caller_key) ((rowsOf t.slots)[i.val]?.join) with
      | none => exact ⟨(rows, full, next), upsert_loop_none t h.caller_key rows full next i hi hk, trivial⟩
      | some x =>
        by_cases hn : next.val < H.val
        · obtain ⟨rows', hput, _⟩ := put_slot_spec rows next (some x)
          exact ⟨(rows', full, core.num.Usize.saturating_add next 1#usize),
            upsert_loop_some_lt t h.caller_key rows rows' full next i x hi hk hn hput, trivial⟩
        · exact ⟨(rows, true, next), upsert_loop_some_ge t h.caller_key rows full next i x hi hk hn, trivial⟩)
    (by
      rintro ⟨rows, full, next⟩ i hi _
      exact ⟨(t, rows, full), upsert_loop_done t h.caller_key rows full next i hi, trivial⟩)
    _ (rows1, decide (H = 0#usize), 1#usize) 0#usize (by simp) rfl trivial
  simp only at hloop
  unfold holders.HolderTable.impl.upsert
  simp only [hrows1, bind_ok]
  rw [hloop]
  cases full <;> simp

theorem HolderTable_remove_total {H : Std.Usize} (t : holders.HolderTable H) (k : Std.U64) :
    ∃ y, holders.HolderTable.impl.remove t k = ok y := by
  obtain ⟨f, hf⟩ := HolderTable_find_total t k
  obtain ⟨a, ha, _⟩ := edit_slots_eq t.slots (.Drop k)
  simp [holders.HolderTable.impl.remove, hf, ha]

theorem HolderTable_set_peer_status_total {H : Std.Usize} (t : holders.HolderTable H)
    (r : relay.TopicRelation) : ∃ y, holders.HolderTable.impl.set_peer_status t r = ok y := by
  obtain ⟨a, ha, _⟩ := edit_slots_eq t.slots (.SetPeer r)
  simp [holders.HolderTable.impl.set_peer_status, ha]

/-! ## `state` -/

section State
variable {H : Std.Usize}


theorem RemoteAttempt_time_out_total (a : state.RemoteAttempt) (v : relay.RelayVersion)
    (now id : Std.U64) : ∃ y, state.RemoteAttempt.impl.time_out a v now id = ok y := by
  obtain ⟨y, hy, _⟩ := RemoteAttempt_time_out_spec { version := absVersion v } a v now id rfl
  exact ⟨y, hy⟩

theorem RemoteAttempt_queue_total (a : state.RemoteAttempt) (id : Std.U64) :
    ∃ y, state.RemoteAttempt.impl.queue a id = ok y := by
  obtain ⟨y, hy, _⟩ := RemoteAttempt_queue_spec {} a id { calls := [absCall a] } rfl
  exact ⟨y, hy⟩

theorem is_live_start_total (r : (state.SubscriptionState H)) (a : state.RemoteAttempt) :
    ∃ y, state.SubscriptionState.impl.is_live_start r a = ok y := ⟨_, is_live_start_eq r a⟩

theorem SubscriptionState_live_start_total (r : (state.SubscriptionState H)) :
    ∃ y, state.SubscriptionState.impl.live_start r = ok y := by
  unfold state.SubscriptionState.impl.live_start
  cases r.parts.current_start with
  | none => exact ⟨_, rfl⟩
  | some a => simp only [is_live_start_eq, bind_ok]; split <;> exact ⟨_, rfl⟩

theorem live_start_window_total (r : (state.SubscriptionState H)) :
    ∃ y, state.SubscriptionState.impl.live_start_window r = ok y := by
  unfold state.SubscriptionState.impl.live_start_window
  cases r.parts.current_start with
  | none => exact ⟨_, rfl⟩
  | some a => simp only [is_live_start_eq, bind_ok]; split <;> exact ⟨_, rfl⟩

theorem SubscriptionState_has_stop_debt_total (r : (state.SubscriptionState H)) :
    ∃ y, state.SubscriptionState.impl.has_stop_debt r = ok y := ⟨_, has_stop_debt_eq r⟩

theorem SubscriptionState_needs_remote_start_total (r : (state.SubscriptionState H))
    (p : relay.TopicPolicy) (t : (holders.HolderTable H)) :
    ∃ y, state.SubscriptionState.impl.needs_remote_start r p t = ok y := by
  obtain ⟨o, ho⟩ := live_start_window_total r
  obtain ⟨d, hd⟩ := HolderTable_has_peer_demand_total t
  unfold state.SubscriptionState.impl.needs_remote_start
  simp only [ho, hd, has_stop_debt_eq, bind_ok]
  cases o with
  | some w =>
    obtain ⟨c, hc⟩ := HolderTable_covers_peer_demand_total t r.parts.now_ms w
    cases c <;> simp [hc]
  | none =>
    cases r.parts.established with
    | none => simp
    | some g =>
      obtain ⟨c, hc⟩ := HolderTable_covers_peer_demand_total t r.parts.now_ms g
      cases c <;> simp [hc]

theorem SubscriptionState_is_attempt_required_total (r : (state.SubscriptionState H))
    (a : state.RemoteAttempt) : ∃ y, state.SubscriptionState.impl.is_attempt_required r a = ok y := by
  obtain ⟨d, hd⟩ := HolderTable_has_peer_demand_total r.parts.holders
  unfold state.SubscriptionState.impl.is_attempt_required
  cases a.lifecycle <;> cases a.command <;> simp [hd]

theorem SubscriptionState_plan_attempt_total (r : (state.SubscriptionState H)) (k : relay.RelayKind)
    (timing : state.AttemptTiming) (w : expiry.ExpiryWindow) :
    ∃ y, state.SubscriptionState.impl.plan_attempt r k timing w = ok y := by
  unfold state.SubscriptionState.impl.plan_attempt
  simp only [lift, bind_ok]
  cases U64.checked_add r.parts.now_ms timing.timeout_ms <;>
    cases U64.checked_add r.parts.now_ms timing.rpc_deadline_ms <;> simp

theorem SubscriptionState_is_expiry_stop_due_total (r : (state.SubscriptionState H))
    (p : relay.TopicPolicy) (now : Std.U64) (lease : Bool) :
    ∃ y, state.SubscriptionState.impl.is_expiry_stop_due r p now lease = ok y := by
  unfold state.SubscriptionState.impl.is_expiry_stop_due
  rw [HolderTable_is_empty_spec (fun _ => ⟨"", 0, 0, 0, 0⟩), HolderTable_has_alive_holder_spec (fun _ => ⟨"", 0, 0, 0, 0⟩)]
  cases r.parts.active_stop with
  | none => cases p.version <;> simp
  | some a =>
    obtain ⟨i, e, k, d, w, ph, sq, rp⟩ := a
    cases ph <;> cases p.version <;> simp

theorem age_slot_total (o : Option state.RemoteAttempt) (t : Std.U64) :
    ∃ y, state.age_slot o t = ok y := by
  obtain ⟨o', e, h, _⟩ := age_slot_spec o t
  exact ⟨_, h⟩

theorem SubscriptionState_age_total (r : (state.SubscriptionState H)) (target : Std.U64) :
    ∃ y, state.SubscriptionState.impl.age r target = ok y := by
  obtain ⟨t, hclamp⟩ : ∃ t, (if target > r.parts.now_ms then ok target else ok r.parts.now_ms :
      Result Std.U64) = ok t := by split <;> exact ⟨_, rfl⟩
  obtain ⟨ht, hht, _⟩ := HolderTable_expire_spec (fun _ => ⟨"", 0, 0, 0, 0⟩) r.parts.holders t
  obtain ⟨d, hd⟩ := HolderTable_has_peer_demand_total ht
  obtain ⟨⟨o1, e1⟩, h1⟩ := age_slot_total (if d then r.parts.current_start else none) t
  obtain ⟨⟨o2, e2⟩, h2⟩ := age_slot_total r.parts.active_stop t
  unfold state.SubscriptionState.impl.age
  have hret : (if d = true then ok r.parts.current_start else ok none : Result (Option state.RemoteAttempt)) =
      ok (if d then r.parts.current_start else none) := by cases d <;> rfl
  simp only [hclamp, hht, hd, bind_ok, core.option.Option.take]
  revert h1
  cases d <;> intro h1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;>
    simp [h1, h2, ExpiryWindow_is_alive_spec] <;>
    cases r.parts.established <;> cases r.parts.remote_status <;> simp <;>
    (repeat' split) <;> simp

theorem SubscriptionState_apply_fanout_total (r : (state.SubscriptionState H)) (rel : relay.TopicRelation)
    (g : expiry.ExpiryWindow) : ∃ y, state.SubscriptionState.impl.apply_fanout r rel g = ok y := by
  obtain ⟨ht, hht⟩ := HolderTable_set_peer_status_total r.parts.holders rel
  unfold state.SubscriptionState.impl.apply_fanout
  cases rel <;> simp [hht]

theorem SubscriptionState_fire_timer_total (r : (state.SubscriptionState H)) (v : relay.RelayVersion)
    (id : Std.U64) : ∃ y, state.SubscriptionState.impl.fire_timer r v id = ok y := by
  obtain ⟨o1, h1, _⟩ := time_out_slot_spec { version := absVersion v } r.parts.current_start v
    r.parts.now_ms id rfl
  obtain ⟨o2, h2, _⟩ := time_out_slot_spec { version := absVersion v } r.parts.active_stop v
    r.parts.now_ms id rfl
  unfold state.SubscriptionState.impl.fire_timer
  simp only [core.option.Option.take]
  simp [h1, h2]

theorem SubscriptionState_queue_retry_total (r : (state.SubscriptionState H)) (id : Std.U64) :
    ∃ y, state.SubscriptionState.impl.queue_retry r id = ok y := by
  obtain ⟨o1, h1, _⟩ := queue_slot_spec {} r.parts.current_start id
  obtain ⟨o2, h2, _⟩ := queue_slot_spec {} r.parts.active_stop id
  unfold state.SubscriptionState.impl.queue_retry
  simp only [core.option.Option.take]
  simp [h1, h2]

theorem SubscriptionState_reset_total (r : (state.SubscriptionState H)) (c : state.ResetCaller) :
    ∃ y, state.SubscriptionState.impl.reset r c = ok y := by
  unfold state.SubscriptionState.impl.reset
  cases c
  · simp only [lift, bind_ok, ↓reduceIte]
    cases U64.checked_add r.parts.episode 1#u64 <;>
      simp [holders.HolderTable.impl.new, expiry.ExpiryWindow.impl.unbounded, expiry.StopDebt.impl.cleared]
  · simp

end State

end UpSubscriptionCore
