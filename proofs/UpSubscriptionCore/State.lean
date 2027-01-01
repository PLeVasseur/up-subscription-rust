-- SPDX-License-Identifier: Apache-2.0
import UpSubscriptionCore.Holders

/-!
# `state`: attempts and subscription state against `UPProtocol.Spec.Execution.Subscription`

`Refines p uriOf r s` relates a whole Rust `SubscriptionState` to a spec `State`: every Rust
field is pinned to the spec field or summary it implements, the holder flags agree with the
policy, and the two call slots are exactly the spec's Subscribe and Unsubscribe calls
(`s.calls` filtered by kind). Every transition below maps a refining pair to a refining pair,
so the theorems compose along any sequence of transitions, and the relation is itself the
frame condition: a field a transition must not touch is pinned on both sides.

The spec fields with no Rust counterpart in this bounded core are unconstrained: the output
`log`, `leases`, `peer`, `rejected`, observer registries and handle bindings,
`supersededStarts`, `answeredSuperseded`, `stopRecords`, `settledStops` (beyond
`lastStopConfirmed`), `retryCmd` and `transit`. A spec state with two calls of one kind has
no Rust representation; `issue` never creates one (`calls := c :: keep`, where `keep` holds
other stops only on a stop retry, after `retry` removed the retried call).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Execution UPProtocol.Execution.Subscription

namespace UpSubscriptionCore

variable {H : Std.Usize}

/-- Rust state `r` implements spec state `s` under policy `p` and caller map `uriOf`. -/
structure Refines (p : Policy) (uriOf : Std.U64 → Uri) (r : (state.SubscriptionState H))
    (s : State) : Prop where
  now : s.now = r.parts.now_ms.val
  holders : s.holders = absHolders uriOf r.parts.holders
  agree : TableAgree p uriOf r.parts.holders
  remoteStatus : s.remoteStatus = absRelation r.parts.remote_status
  established : s.established = r.parts.established.map absOptions
  promised : s.promised = absOptions r.parts.promised
  episode : s.episode = r.parts.episode.val
  next : s.next = r.parts.next_attempt_id.val
  starts : s.calls.filter (·.kind == .start) = (r.parts.current_start.map absCall).toList
  stops : s.calls.filter (·.kind == .stop) = (r.parts.active_stop.map absCall).toList
  unresolved : s.unresolved = r.parts.stop_debt.unresolved
  pending : s.pendingStops.length = r.parts.stop_debt.pending_stop_count.val
  confirmed : s.lastStopConfirmed = r.parts.stop_debt.latest_confirmed
  nextCmd : s.nextCmd = r.parts.next_stop_cmd.val
  failed : s.failed = r.parts.failed
  remotePending : s.remotePending = r.parts.remote_pending
  seq : s.seq = r.parts.sequence.val
  peerSeq : s.peerSeq = r.parts.peer_sequence.map (·.val)

/-! ## Call lists split by kind -/

theorem filter_kind_map (l : List Call) (g : Call → Call) (hg : ∀ c, (g c).kind = c.kind)
    (k : Kind) : (l.map g).filter (·.kind == k) = (l.filter (·.kind == k)).map g := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.filter_cons, hg]
    split <;> simp [ih]

theorem filter_kind_comm (l : List Call) (q : Call → Bool) (k : Kind) :
    (l.filter q).filter (·.kind == k) = (l.filter (·.kind == k)).filter q := by
  simp only [List.filter_filter]
  congr 1
  funext c
  exact Bool.and_comm _ _

theorem filter_start_stop (l : List Call) :
    (l.filter (·.kind == .stop)).filter (·.kind == .start) = [] := by
  induction l with
  | nil => rfl
  | cons c cs ih => cases hk : c.kind <;> simp [hk, ih]

theorem filter_stop_stop (l : List Call) :
    (l.filter (·.kind == .stop)).filter (·.kind == .stop) = l.filter (·.kind == .stop) := by
  simp [List.filter_filter]

theorem any_by_kind (l : List Call) (f : Call → Bool) :
    l.any f = ((l.filter (·.kind == .start)).any f || (l.filter (·.kind == .stop)).any f) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨x, hx, hf⟩
    cases hk : x.kind
    · exact Or.inl ⟨x, ⟨hx, by simp [hk]⟩, hf⟩
    · exact Or.inr ⟨x, ⟨hx, by simp [hk]⟩, hf⟩
  · rintro (⟨x, ⟨hx, _⟩, hf⟩ | ⟨x, ⟨hx, _⟩, hf⟩) <;> exact ⟨x, hx, hf⟩

theorem find_start (l : List Call) (P : Call → Bool) :
    l.find? (fun c => c.kind == .start && P c) = (l.filter (·.kind == .start)).find? P := by
  induction l with
  | nil => rfl
  | cons c cs ih => cases hk : c.kind <;> simp [List.find?_cons, hk, ih]

theorem slot_filter (o : Option state.RemoteAttempt) (q : Call → Bool) :
    (o.map absCall).toList.filter q =
      ((match o with
        | some a => if q (absCall a) then some a else none
        | none => none).map absCall).toList := by
  cases o with
  | none => rfl
  | some a => by_cases h : q (absCall a) <;> simp [h]

theorem absCall_kind (a : state.RemoteAttempt) : (absCall a).kind = absKind a.command := rfl

/-! ## Attempts -/

theorem RemoteAttempt_attempt_id_spec (a : state.RemoteAttempt) :
    state.RemoteAttempt.impl.attempt_id a = ok a.wire_id := rfl

theorem RemoteAttempt_episode_spec (a : state.RemoteAttempt) :
    state.RemoteAttempt.impl.episode a = ok a.generation := rfl

theorem RemoteAttempt_kind_spec (a : state.RemoteAttempt) :
    state.RemoteAttempt.impl.kind a = ok a.command := rfl

theorem RemoteAttempt_due_ms_spec (a : state.RemoteAttempt) :
    state.RemoteAttempt.impl.due_ms a = ok a.retry_due_ms := rfl

theorem RemoteAttempt_window_spec (a : state.RemoteAttempt) :
    state.RemoteAttempt.impl.window a = ok a.options := rfl

theorem RemoteAttempt_phase_spec (a : state.RemoteAttempt) :
    state.RemoteAttempt.impl.phase a = ok a.lifecycle := rfl

theorem RemoteAttempt_sequence_spec (a : state.RemoteAttempt) :
    state.RemoteAttempt.impl.sequence a = ok a.transport_sequence := rfl

theorem RemoteAttempt_rpc_due_ms_spec (a : state.RemoteAttempt) :
    state.RemoteAttempt.impl.rpc_due_ms a = ok a.request_deadline_ms := rfl

/-- `time_out` is spec `timeout` (v3 waits one tick past `due`, through `decisionTime`). -/
theorem RemoteAttempt_time_out_spec (p : Policy) (a : state.RemoteAttempt)
    (version : relay.RelayVersion) (now_ms target_id : Std.U64)
    (hv : absVersion version = p.version) :
    ∃ a', state.RemoteAttempt.impl.time_out a version now_ms target_id = ok a' ∧
      absCall a' = timeout p now_ms.val target_id.val (absCall a) := by
  obtain ⟨id, ep, k, due, w, ph, sq, rpc⟩ := a
  unfold state.RemoteAttempt.impl.time_out timeout decisionTime
  rw [← hv]
  cases ph <;> cases version <;> simp [absCall, absPhase, absVersion] <;>
    split_ifs <;> simp_all

/-- `queue` is the per-call update of spec `step … (.queue id)`. -/
theorem RemoteAttempt_queue_spec (p : Policy) (a : state.RemoteAttempt) (target_id : Std.U64)
    (s : State) (hs : s.calls = [absCall a]) :
    ∃ a', state.RemoteAttempt.impl.queue a target_id = ok a' ∧
      (step p s (.queue target_id.val)).calls = [absCall a'] := by
  obtain ⟨id, ep, k, due, w, ph, sq, rpc⟩ := a
  unfold state.RemoteAttempt.impl.queue
  simp only [step, hs, List.map_cons, List.map_nil]
  cases ph <;> simp [absCall, absPhase]
  split_ifs <;> simp_all

/-- `supersede` is spec `supersede`: only a live stop ends, every other call is unchanged. -/
theorem RemoteAttempt_supersede_spec (a : state.RemoteAttempt) :
    ∃ a', state.RemoteAttempt.impl.supersede a = ok a' ∧
      absCall a' = Subscription.supersede (absCall a) := by
  obtain ⟨id, ep, k, due, w, ph, sq, rpc⟩ := a
  unfold state.RemoteAttempt.impl.supersede Subscription.supersede
  cases k <;> cases ph <;> simp [absCall, absKind, absPhase]

theorem RemoteAttempt_has_ended_spec (a : state.RemoteAttempt) (now_ms : Std.U64) :
    state.RemoteAttempt.impl.has_ended a now_ms =
      ok ((absCall a).phase == .superseded && decide (now_ms.val > (absCall a).due)) := by
  obtain ⟨id, ep, k, due, w, ph, sq, rpc⟩ := a
  unfold state.RemoteAttempt.impl.has_ended
  cases ph <;> simp [absCall, absPhase]

/-! ## Construction and accessors -/

theorem ResetCaller_from_caller_type_spec (code : Std.U16) :
    state.ResetCaller.impl.from_caller_type code =
      ok (if code.val = 0 then .Service else .Other) := by
  unfold state.ResetCaller.impl.from_caller_type state.SERVICE_CALLER_TYPE
  by_cases h : code = 0#u16
  · simp [h]
  · have : code.val ≠ 0 := fun hv => h (by scalar_tac)
    simp [h, this]

/-- The empty state refines the spec's empty state at the same clock, for every policy. -/
theorem SubscriptionState_new_spec (p : Policy) (uriOf : Std.U64 → Uri) (now_ms : Std.U64) :
    ∃ r, state.SubscriptionState.impl.new H now_ms = ok r ∧ Refines p uriOf r { now := now_ms.val } := by
  obtain ⟨t, ht, htAbs, htAgree⟩ := HolderTable_new_spec (H := H) uriOf
  unfold state.SubscriptionState.impl.new
  simp only [ht, bind_ok, expiry.ExpiryWindow.impl.unbounded, expiry.StopDebt.impl.cleared]
  refine ⟨_, rfl, ?_⟩
  exact { now := rfl, holders := htAbs.symm, agree := htAgree p, remoteStatus := rfl,
          established := rfl, promised := rfl, episode := rfl, next := rfl, starts := rfl,
          stops := rfl, unresolved := rfl, pending := rfl,
          confirmed := by simp [State.lastStopConfirmed], nextCmd := rfl, failed := rfl,
          remotePending := rfl, seq := rfl, peerSeq := rfl }

/-- Structural, generation, peer-demand, and counter invariants enforced by
`validate_parts` and `from_parts`, and preserved by every state transition. -/
structure PartsValid (parts : state.StateParts H) : Prop where
  startKind : ∀ a, parts.current_start = some a → a.command = .Subscribe
  stopKind : ∀ b, parts.active_stop = some b → b.command = .Unsubscribe
  startEpisode : ∀ a, parts.current_start = some a → a.generation = parts.episode
  stopEpisode : ∀ b, parts.active_stop = some b → b.generation = parts.episode
  startDemand : parts.current_start.isSome = true →
    (rowsOf parts.holders.slots).any (slotHits · .Peer) = true
  startAttemptId : ∀ a, parts.current_start = some a → a.wire_id.val < parts.next_attempt_id.val
  stopAttemptId : ∀ b, parts.active_stop = some b → b.wire_id.val < parts.next_attempt_id.val
  distinctAttemptId : ∀ a b, parts.current_start = some a → parts.active_stop = some b →
    a.wire_id ≠ b.wire_id
  startSequence : ∀ a, parts.current_start = some a →
    a.transport_sequence.val < parts.sequence.val
  stopSequence : ∀ b, parts.active_stop = some b →
    b.transport_sequence.val < parts.sequence.val
  distinctSequence : ∀ a b, parts.current_start = some a → parts.active_stop = some b →
    a.transport_sequence ≠ b.transport_sequence
  peerSequence : ∀ ps, parts.peer_sequence = some ps → ps.val < parts.sequence.val

/-- The invariant a `StateRefusal` names is genuinely violated by `parts`. -/
def PartsBroken (parts : state.StateParts H) : state.StateRefusal → Prop
  | .StartSlotKind => ∃ a, parts.current_start = some a ∧ a.command = .Unsubscribe
  | .StopSlotKind => ∃ b, parts.active_stop = some b ∧ b.command = .Subscribe
  | .StartSlotEpisode => ∃ a, parts.current_start = some a ∧ a.generation ≠ parts.episode
  | .StopSlotEpisode => ∃ b, parts.active_stop = some b ∧ b.generation ≠ parts.episode
  | .StartWithoutPeerDemand =>
      parts.current_start.isSome = true ∧
      (rowsOf parts.holders.slots).any (slotHits · .Peer) = false
  | .StartSlotAttemptId =>
      ∃ a, parts.current_start = some a ∧ parts.next_attempt_id.val ≤ a.wire_id.val
  | .StopSlotAttemptId =>
      ∃ b, parts.active_stop = some b ∧ parts.next_attempt_id.val ≤ b.wire_id.val
  | .DuplicateAttemptId =>
      ∃ a b, parts.current_start = some a ∧ parts.active_stop = some b ∧ a.wire_id = b.wire_id
  | .StartSlotSequence =>
      ∃ a, parts.current_start = some a ∧ parts.sequence.val ≤ a.transport_sequence.val
  | .StopSlotSequence =>
      ∃ b, parts.active_stop = some b ∧ parts.sequence.val ≤ b.transport_sequence.val
  | .DuplicateSequence =>
      ∃ a b, parts.current_start = some a ∧ parts.active_stop = some b ∧
        a.transport_sequence = b.transport_sequence
  | .PeerSequenceAhead =>
      ∃ ps, parts.peer_sequence = some ps ∧ parts.sequence.val ≤ ps.val

private theorem branchBool (p : Prop) [Decidable p] :
    (if p then ok true else ok false : Result Bool) = ok (decide p) := by
  by_cases hp : p <;> simp [hp]

private theorem branchNot (p : Prop) [Decidable p] :
    (if p then ok false else ok true : Result Bool) = ok (decide (¬ p)) := by
  by_cases hp : p <;> simp [hp]

theorem PartsBroken.invalid {parts : state.StateParts H} {e : state.StateRefusal}
    (h : PartsBroken parts e) : ¬ PartsValid parts := by
  intro v
  cases e <;> simp only [PartsBroken] at h
  · obtain ⟨a, ha, he⟩ := h; cases (v.startKind a ha).symm.trans he
  · obtain ⟨a, ha, he⟩ := h; cases (v.stopKind a ha).symm.trans he
  · obtain ⟨a, ha, he⟩ := h; exact he (v.startEpisode a ha)
  · obtain ⟨a, ha, he⟩ := h; exact he (v.stopEpisode a ha)
  · cases (v.startDemand h.1).symm.trans h.2
  · obtain ⟨a, ha, he⟩ := h; exact Nat.not_lt_of_ge he (v.startAttemptId a ha)
  · obtain ⟨a, ha, he⟩ := h; exact Nat.not_lt_of_ge he (v.stopAttemptId a ha)
  · obtain ⟨a, b, ha, hb, he⟩ := h; exact v.distinctAttemptId a b ha hb he
  · obtain ⟨a, ha, he⟩ := h; exact Nat.not_lt_of_ge he (v.startSequence a ha)
  · obtain ⟨a, ha, he⟩ := h; exact Nat.not_lt_of_ge he (v.stopSequence a ha)
  · obtain ⟨a, b, ha, hb, he⟩ := h; exact v.distinctSequence a b ha hb he
  · obtain ⟨a, ha, he⟩ := h; exact Nat.not_lt_of_ge he (v.peerSequence a ha)

private theorem refused {parts : state.StateParts H} {e : state.StateRefusal}
    (h : PartsBroken parts e) : ¬ PartsValid parts ∧ PartsBroken parts e :=
  ⟨h.invalid, h⟩

private theorem validate_parts_peer_tail (parts : state.StateParts H)
    (h1 : ∀ a, parts.current_start = some a → a.command = .Subscribe)
    (h2 : ∀ b, parts.active_stop = some b → b.command = .Unsubscribe)
    (h3 : ∀ a, parts.current_start = some a → a.generation = parts.episode)
    (h4 : ∀ b, parts.active_stop = some b → b.generation = parts.episode)
    (h5 : parts.current_start.isSome = true →
      (rowsOf parts.holders.slots).any (slotHits · .Peer) = true)
    (h6 : ∀ a, parts.current_start = some a → a.wire_id.val < parts.next_attempt_id.val)
    (h7 : ∀ b, parts.active_stop = some b → b.wire_id.val < parts.next_attempt_id.val)
    (h8 : ∀ a b, parts.current_start = some a → parts.active_stop = some b →
      a.wire_id ≠ b.wire_id)
    (h9 : ∀ a, parts.current_start = some a → a.transport_sequence.val < parts.sequence.val)
    (h10 : ∀ b, parts.active_stop = some b → b.transport_sequence.val < parts.sequence.val)
    (h11 : ∀ a b, parts.current_start = some a → parts.active_stop = some b →
      a.transport_sequence ≠ b.transport_sequence) :
    match (match parts.peer_sequence with
      | some ps =>
        if parts.sequence.val ≤ ps.val then core.result.Result.Err state.StateRefusal.PeerSequenceAhead
        else core.result.Result.Ok ()
      | none => core.result.Result.Ok ()) with
    | .Ok _ => PartsValid parts
    | .Err e => ¬ PartsValid parts ∧ PartsBroken parts e := by
  cases hp : parts.peer_sequence with
  | none =>
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun _ h => by simp [hp] at h⟩
  | some ps =>
    by_cases hps : parts.sequence.val ≤ ps.val
    · simp only [hps, ↓reduceIte]
      exact refused (e := .PeerSequenceAhead) ⟨ps, hp, hps⟩
    · simp only [hps, ↓reduceIte]
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
      intro ps' hps'
      rw [hp] at hps'
      cases hps'
      omega

private theorem validate_parts_none_none (parts : state.StateParts H)
    (hs : parts.current_start = none) (ht : parts.active_stop = none) :
    ∃ res, state.SubscriptionState.impl.validate_parts parts = ok res ∧
      match res with
      | .Ok _ => PartsValid parts
      | .Err e => ¬ PartsValid parts ∧ PartsBroken parts e := by
  have hval : state.SubscriptionState.impl.validate_parts parts =
      ok (match parts.peer_sequence with
        | some ps =>
          if parts.sequence.val ≤ ps.val then core.result.Result.Err state.StateRefusal.PeerSequenceAhead
          else core.result.Result.Ok ()
        | none => core.result.Result.Ok ()) := by
    simp only [state.SubscriptionState.impl.validate_parts, hs, ht, core.option.Option.is_some]
    cases parts.peer_sequence with
    | none => simp
    | some ps =>
      by_cases hps : parts.sequence.val ≤ ps.val <;> simp [hps]
  refine ⟨_, hval, validate_parts_peer_tail parts ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp [hs, ht]

private theorem validate_parts_none_some (parts : state.StateParts H) (b : state.RemoteAttempt)
    (hs : parts.current_start = none) (ht : parts.active_stop = some b) :
    ∃ res, state.SubscriptionState.impl.validate_parts parts = ok res ∧
      match res with
      | .Ok _ => PartsValid parts
      | .Err e => ¬ PartsValid parts ∧ PartsBroken parts e := by
  cases hb : b.command with
  | Subscribe =>
    refine ⟨.Err .StopSlotKind, ?_, refused ⟨b, ht, hb⟩⟩
    simp [state.SubscriptionState.impl.validate_parts, hs, ht, hb]
  | Unsubscribe =>
    have hstop : ({ b with command := relay.RelayKind.Unsubscribe } : state.RemoteAttempt) = b := by
      cases b; cases hb; rfl
    by_cases hep : b.generation.val = parts.episode.val
    · have hepEq : b.generation = parts.episode := UScalar.eq_of_val_eq hep
      by_cases hid : parts.next_attempt_id.val ≤ b.wire_id.val
      · refine ⟨.Err .StopSlotAttemptId, ?_, refused ⟨b, ht, hid⟩⟩
        simp [state.SubscriptionState.impl.validate_parts, hs, ht, hb, hstop, hep, hid,
          core.option.Option.is_some]
      · by_cases hsq : parts.sequence.val ≤ b.transport_sequence.val
        · refine ⟨.Err .StopSlotSequence, ?_, refused ⟨b, ht, hsq⟩⟩
          simp [state.SubscriptionState.impl.validate_parts, hs, ht, hb, hstop, hep, hid, hsq,
            core.option.Option.is_some]
        · have hval : state.SubscriptionState.impl.validate_parts parts =
              ok (match parts.peer_sequence with
                | some ps =>
                  if parts.sequence.val ≤ ps.val then core.result.Result.Err state.StateRefusal.PeerSequenceAhead
                  else core.result.Result.Ok ()
                | none => core.result.Result.Ok ()) := by
            cases hp : parts.peer_sequence with
            | none =>
              simp [state.SubscriptionState.impl.validate_parts, hs, ht, hb, hstop, hep, hid, hsq,
                core.option.Option.is_some, hp]
            | some ps =>
              by_cases hps : parts.sequence.val ≤ ps.val <;>
                simp [state.SubscriptionState.impl.validate_parts, hs, ht, hb, hstop, hep, hid, hsq,
                  core.option.Option.is_some, hp, hps]
          refine ⟨_, hval, validate_parts_peer_tail parts ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
            simp [hs, ht, hb, hepEq] <;> omega
    · refine ⟨.Err .StopSlotEpisode, ?_, refused ⟨b, ht, fun h => hep (congrArg UScalar.val h)⟩⟩
      simp [state.SubscriptionState.impl.validate_parts, hs, ht, hb, hstop, hep]

private theorem validate_parts_some_none (parts : state.StateParts H) (a : state.RemoteAttempt)
    (hs : parts.current_start = some a) (ht : parts.active_stop = none) :
    ∃ res, state.SubscriptionState.impl.validate_parts parts = ok res ∧
      match res with
      | .Ok _ => PartsValid parts
      | .Err e => ¬ PartsValid parts ∧ PartsBroken parts e := by
  cases ha : a.command with
  | Unsubscribe =>
    refine ⟨.Err .StartSlotKind, ?_, refused ⟨a, hs, ha⟩⟩
    simp [state.SubscriptionState.impl.validate_parts, hs, ha]
  | Subscribe =>
    have hstart : ({ a with command := relay.RelayKind.Subscribe } : state.RemoteAttempt) = a := by
      cases a; cases ha; rfl
    by_cases hep : a.generation.val = parts.episode.val
    · have hepEq : a.generation = parts.episode := UScalar.eq_of_val_eq hep
      cases hdem : (rowsOf parts.holders.slots).any (slotHits · .Peer) with
      | false =>
        refine ⟨.Err .StartWithoutPeerDemand, ?_, refused ⟨by simp [hs], hdem⟩⟩
        simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hstart, hep,
          core.option.Option.is_some, holders.HolderTable.impl.has_peer_demand, any_slot_eq, hdem]
      | true =>
        by_cases hid : parts.next_attempt_id.val ≤ a.wire_id.val
        · refine ⟨.Err .StartSlotAttemptId, ?_, refused ⟨a, hs, hid⟩⟩
          simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hstart, hep, hid,
            core.option.Option.is_some, holders.HolderTable.impl.has_peer_demand, any_slot_eq, hdem]
        · by_cases hsq : parts.sequence.val ≤ a.transport_sequence.val
          · refine ⟨.Err .StartSlotSequence, ?_, refused ⟨a, hs, hsq⟩⟩
            simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hstart, hep, hid, hsq,
              core.option.Option.is_some, holders.HolderTable.impl.has_peer_demand, any_slot_eq, hdem]
          · have hval : state.SubscriptionState.impl.validate_parts parts =
                ok (match parts.peer_sequence with
                  | some ps =>
                    if parts.sequence.val ≤ ps.val then core.result.Result.Err state.StateRefusal.PeerSequenceAhead
                    else core.result.Result.Ok ()
                  | none => core.result.Result.Ok ()) := by
              cases hp : parts.peer_sequence with
              | none =>
                simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hstart, hep, hid, hsq,
                  core.option.Option.is_some, holders.HolderTable.impl.has_peer_demand, any_slot_eq,
                  hdem, hp]
              | some ps =>
                by_cases hps : parts.sequence.val ≤ ps.val <;>
                  simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hstart, hep, hid, hsq,
                    core.option.Option.is_some, holders.HolderTable.impl.has_peer_demand, any_slot_eq,
                    hdem, hp, hps]
            refine ⟨_, hval, validate_parts_peer_tail parts ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
              simp [hs, ht, ha, hepEq, hdem] <;> omega
    · refine ⟨.Err .StartSlotEpisode, ?_, refused ⟨a, hs, fun h => hep (congrArg UScalar.val h)⟩⟩
      simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hstart, hep]

private theorem validate_parts_some_some (parts : state.StateParts H)
    (a b : state.RemoteAttempt)
    (hs : parts.current_start = some a) (ht : parts.active_stop = some b) :
    ∃ res, state.SubscriptionState.impl.validate_parts parts = ok res ∧
      match res with
      | .Ok _ => PartsValid parts
      | .Err e => ¬ PartsValid parts ∧ PartsBroken parts e := by
  cases ha : a.command with
  | Unsubscribe =>
    refine ⟨.Err .StartSlotKind, ?_, refused ⟨a, hs, ha⟩⟩
    simp [state.SubscriptionState.impl.validate_parts, hs, ha]
  | Subscribe =>
    have hstart : ({ a with command := relay.RelayKind.Subscribe } : state.RemoteAttempt) = a := by
      cases a; cases ha; rfl
    cases hb : b.command with
    | Subscribe =>
      refine ⟨.Err .StopSlotKind, ?_, refused ⟨b, ht, hb⟩⟩
      simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hb]
    | Unsubscribe =>
      have hstop : ({ b with command := relay.RelayKind.Unsubscribe } : state.RemoteAttempt) = b := by
        cases b; cases hb; rfl
      by_cases hepA : a.generation.val = parts.episode.val
      · have hepAEq : a.generation = parts.episode := UScalar.eq_of_val_eq hepA
        by_cases hepB : b.generation.val = parts.episode.val
        · have hepBEq : b.generation = parts.episode := UScalar.eq_of_val_eq hepB
          cases hdem : (rowsOf parts.holders.slots).any (slotHits · .Peer) with
          | false =>
            refine ⟨.Err .StartWithoutPeerDemand, ?_, refused ⟨by simp [hs], hdem⟩⟩
            simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hb, hstart, hstop,
              hepA, hepB, core.option.Option.is_some, holders.HolderTable.impl.has_peer_demand,
              any_slot_eq, hdem]
          | true =>
            by_cases hidA : parts.next_attempt_id.val ≤ a.wire_id.val
            · refine ⟨.Err .StartSlotAttemptId, ?_, refused ⟨a, hs, hidA⟩⟩
              simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hb, hstart, hstop,
                hepA, hepB, hidA, core.option.Option.is_some,
                holders.HolderTable.impl.has_peer_demand, any_slot_eq, hdem]
            · by_cases hidB : parts.next_attempt_id.val ≤ b.wire_id.val
              · refine ⟨.Err .StopSlotAttemptId, ?_, refused ⟨b, ht, hidB⟩⟩
                simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hb, hstart, hstop,
                  hepA, hepB, hidA, hidB, core.option.Option.is_some,
                  holders.HolderTable.impl.has_peer_demand, any_slot_eq, hdem]
              · by_cases hdupId : a.wire_id = b.wire_id
                · refine ⟨.Err .DuplicateAttemptId, ?_, refused ⟨a, b, hs, ht, hdupId⟩⟩
                  simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hb, hstop,
                    hepA, hepB, hidB, hdupId, core.option.Option.is_some,
                    holders.HolderTable.impl.has_peer_demand, any_slot_eq, hdem]
                · by_cases hsqA : parts.sequence.val ≤ a.transport_sequence.val
                  · refine ⟨.Err .StartSlotSequence, ?_, refused ⟨a, hs, hsqA⟩⟩
                    simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hb, hstart,
                      hstop, hepA, hepB, hidA, hidB, hdupId, hsqA, core.option.Option.is_some,
                      holders.HolderTable.impl.has_peer_demand, any_slot_eq, hdem]
                  · by_cases hsqB : parts.sequence.val ≤ b.transport_sequence.val
                    · refine ⟨.Err .StopSlotSequence, ?_, refused ⟨b, ht, hsqB⟩⟩
                      simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hb, hstart,
                        hstop, hepA, hepB, hidA, hidB, hdupId, hsqA, hsqB,
                        core.option.Option.is_some, holders.HolderTable.impl.has_peer_demand,
                        any_slot_eq, hdem]
                    · by_cases hdupSq : a.transport_sequence = b.transport_sequence
                      · refine ⟨.Err .DuplicateSequence, ?_, refused ⟨a, b, hs, ht, hdupSq⟩⟩
                        simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hb,
                          hstop, hepA, hepB, hidA, hidB, hdupId, hsqB, hdupSq,
                          core.option.Option.is_some, holders.HolderTable.impl.has_peer_demand,
                          any_slot_eq, hdem]
                      · have hval : state.SubscriptionState.impl.validate_parts parts =
                            ok (match parts.peer_sequence with
                              | some ps =>
                                if parts.sequence.val ≤ ps.val then core.result.Result.Err state.StateRefusal.PeerSequenceAhead
                                else core.result.Result.Ok ()
                              | none => core.result.Result.Ok ()) := by
                          cases hp : parts.peer_sequence with
                          | none =>
                            simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hb,
                              hstart, hstop, hepA, hepB, hidA, hidB, hdupId, hsqA, hsqB, hdupSq,
                              core.option.Option.is_some, holders.HolderTable.impl.has_peer_demand,
                              any_slot_eq, hdem, hp]
                          | some ps =>
                            by_cases hps : parts.sequence.val ≤ ps.val <;>
                              simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hb,
                                hstart, hstop, hepA, hepB, hidA, hidB, hdupId, hsqA, hsqB, hdupSq,
                                core.option.Option.is_some,
                                holders.HolderTable.impl.has_peer_demand, any_slot_eq, hdem, hp, hps]
                        refine ⟨_, hval, validate_parts_peer_tail parts ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
                          simp [hs, ht, ha, hb, hepAEq, hepBEq, hdem] <;>
                          first
                          | exact fun h => hdupId (UScalar.eq_of_val_eq h)
                          | exact fun h => hdupSq (UScalar.eq_of_val_eq h)
                          | omega
        · refine ⟨.Err .StopSlotEpisode, ?_, refused ⟨b, ht, fun h => hepB (congrArg UScalar.val h)⟩⟩
          simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hb, hstart, hstop,
            hepA, hepB]
      · refine ⟨.Err .StartSlotEpisode, ?_, refused ⟨a, hs, fun h => hepA (congrArg UScalar.val h)⟩⟩
        simp [state.SubscriptionState.impl.validate_parts, hs, ht, ha, hb, hstart, hepA]

theorem SubscriptionState_validate_parts_spec (parts : state.StateParts H) :
    ∃ res, state.SubscriptionState.impl.validate_parts parts = ok res ∧
      match res with
      | .Ok _ => PartsValid parts
      | .Err e => ¬ PartsValid parts ∧ PartsBroken parts e := by
  cases hs : parts.current_start with
  | none =>
    cases ht : parts.active_stop with
    | none => exact validate_parts_none_none parts hs ht
    | some b => exact validate_parts_none_some parts b hs ht
  | some a =>
    cases ht : parts.active_stop with
    | none => exact validate_parts_some_none parts a hs ht
    | some b => exact validate_parts_some_some parts a b hs ht

/-- The two directions of the acceptance criterion. -/
theorem SubscriptionState_validate_parts_iff (parts : state.StateParts H) :
    state.SubscriptionState.impl.validate_parts parts = ok (.Ok ()) ↔ PartsValid parts := by
  obtain ⟨c, hc, hv⟩ := SubscriptionState_validate_parts_spec parts
  cases c with
  | Ok u => cases u; exact ⟨fun _ => hv, fun _ => hc⟩
  | Err e =>
    change ¬ PartsValid parts ∧ PartsBroken parts e at hv
    simp [hc, hv.1]

/-- The checked constructor preserves ownership and the precise failed rule. -/
theorem SubscriptionState_from_parts_spec (parts : state.StateParts H) :
    ∃ res check, state.SubscriptionState.impl.from_parts parts = ok res ∧
      state.SubscriptionState.impl.validate_parts parts = ok check ∧
      match res, check with
      | .Ok r, .Ok _ => r.parts = parts ∧ PartsValid r.parts
      | .Err e, .Err refusal => e.parts = parts ∧ e.refusal = refusal ∧
          ¬ PartsValid parts ∧ PartsBroken parts refusal
      | _, _ => False := by
  obtain ⟨c, hc, hv⟩ := SubscriptionState_validate_parts_spec parts
  unfold state.SubscriptionState.impl.from_parts
  cases c <;> simp only [hc, bind_ok] <;> exact ⟨_, _, rfl, rfl, by simpa using hv⟩

private theorem from_parts_rejects_invalid (parts : state.StateParts H) (h : ¬ PartsValid parts) :
    ∃ e, state.SubscriptionState.impl.from_parts parts = ok (.Err e) ∧ e.parts = parts := by
  obtain ⟨r, c, hr, _, hv⟩ := SubscriptionState_from_parts_spec parts
  cases r <;> cases c <;> simp at hv
  · exact (h (hv.1 ▸ hv.2)).elim
  · exact ⟨_, hr, hv.1⟩

theorem SubscriptionState_from_parts_rejects_cross_episode_start
    (parts : state.StateParts H) (a : state.RemoteAttempt)
    (hs : parts.current_start = some a) (hep : a.generation ≠ parts.episode) :
    ∃ e, state.SubscriptionState.impl.from_parts parts = ok (.Err e) ∧ e.parts = parts := by
  exact from_parts_rejects_invalid parts fun v => hep (v.startEpisode a hs)

theorem SubscriptionState_from_parts_rejects_cross_episode_stop
    (parts : state.StateParts H) (b : state.RemoteAttempt)
    (hs : parts.active_stop = some b) (hep : b.generation ≠ parts.episode) :
    ∃ e, state.SubscriptionState.impl.from_parts parts = ok (.Err e) ∧ e.parts = parts := by
  exact from_parts_rejects_invalid parts fun v => hep (v.stopEpisode b hs)

theorem SubscriptionState_into_parts_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.into_parts r = ok r.parts := rfl

theorem SubscriptionState_now_ms_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.now_ms r = ok r.parts.now_ms := by
  rfl

theorem SubscriptionState_holders_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.holders r = ok r.parts.holders := by
  rfl

theorem SubscriptionState_remote_status_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.remote_status r = ok r.parts.remote_status := by
  rfl

theorem SubscriptionState_established_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.established r = ok r.parts.established := by
  rfl

theorem SubscriptionState_promised_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.promised r = ok r.parts.promised := by
  rfl

theorem SubscriptionState_episode_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.episode r = ok r.parts.episode := by
  rfl

theorem SubscriptionState_next_attempt_id_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.next_attempt_id r = ok r.parts.next_attempt_id := by
  rfl

theorem SubscriptionState_current_start_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.current_start r = ok r.parts.current_start := by
  cases h : r.parts.current_start <;> simp [state.SubscriptionState.impl.current_start, h]

theorem SubscriptionState_active_stop_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.active_stop r = ok r.parts.active_stop := by
  cases h : r.parts.active_stop <;> simp [state.SubscriptionState.impl.active_stop, h]

theorem SubscriptionState_stop_debt_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.stop_debt r = ok r.parts.stop_debt := by
  rfl

theorem SubscriptionState_next_stop_cmd_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.next_stop_cmd r = ok r.parts.next_stop_cmd := by
  rfl

theorem SubscriptionState_failed_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.failed r = ok r.parts.failed := by
  rfl

theorem SubscriptionState_remote_pending_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.remote_pending r = ok r.parts.remote_pending := by
  rfl

theorem SubscriptionState_sequence_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.sequence r = ok r.parts.sequence := by
  rfl

theorem SubscriptionState_peer_sequence_spec (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.peer_sequence r = ok r.parts.peer_sequence := by
  rfl

/-! ## Observations through `Refines`

Each read-only getter returns exactly the spec state's field it stands for. -/

section Observations
variable {p : Policy} {uriOf : Std.U64 → Uri} {r : state.SubscriptionState H} {s : State}

theorem SubscriptionState_now_ms_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.now_ms r = ok x ∧ x.val = s.now :=
  ⟨_, rfl, h.now.symm⟩

theorem SubscriptionState_holders_obs (h : Refines p uriOf r s) :
    ∃ t, state.SubscriptionState.impl.holders r = ok t ∧ absHolders uriOf t = s.holders :=
  ⟨_, rfl, h.holders.symm⟩

theorem SubscriptionState_remote_status_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.remote_status r = ok x ∧ absRelation x = s.remoteStatus :=
  ⟨_, rfl, h.remoteStatus.symm⟩

theorem SubscriptionState_established_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.established r = ok x ∧ x.map absOptions = s.established :=
  ⟨_, rfl, h.established.symm⟩

theorem SubscriptionState_promised_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.promised r = ok x ∧ absOptions x = s.promised :=
  ⟨_, rfl, h.promised.symm⟩

theorem SubscriptionState_episode_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.episode r = ok x ∧ x.val = s.episode :=
  ⟨_, rfl, h.episode.symm⟩

theorem SubscriptionState_next_attempt_id_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.next_attempt_id r = ok x ∧ x.val = s.next :=
  ⟨_, rfl, h.next.symm⟩

theorem SubscriptionState_current_start_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.current_start r = ok x ∧
      (x.map absCall).toList = s.calls.filter (·.kind == .start) :=
  ⟨_, SubscriptionState_current_start_spec r, h.starts.symm⟩

theorem SubscriptionState_active_stop_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.active_stop r = ok x ∧
      (x.map absCall).toList = s.calls.filter (·.kind == .stop) :=
  ⟨_, SubscriptionState_active_stop_spec r, h.stops.symm⟩

theorem SubscriptionState_stop_debt_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.stop_debt r = ok x ∧ x.unresolved = s.unresolved ∧
      x.pending_stop_count.val = s.pendingStops.length ∧ x.latest_confirmed = s.lastStopConfirmed :=
  ⟨_, rfl, h.unresolved.symm, h.pending.symm, h.confirmed.symm⟩

theorem SubscriptionState_next_stop_cmd_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.next_stop_cmd r = ok x ∧ x.val = s.nextCmd :=
  ⟨_, rfl, h.nextCmd.symm⟩

theorem SubscriptionState_failed_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.failed r = ok x ∧ x = s.failed :=
  ⟨_, rfl, h.failed.symm⟩

theorem SubscriptionState_remote_pending_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.remote_pending r = ok x ∧ x = s.remotePending :=
  ⟨_, rfl, h.remotePending.symm⟩

theorem SubscriptionState_sequence_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.sequence r = ok x ∧ x.val = s.seq :=
  ⟨_, rfl, h.seq.symm⟩

theorem SubscriptionState_peer_sequence_obs (h : Refines p uriOf r s) :
    ∃ x, state.SubscriptionState.impl.peer_sequence r = ok x ∧ x.map (·.val) = s.peerSeq :=
  ⟨_, rfl, h.peerSeq.symm⟩

end Observations

/-- Each attempt getter reads one field of the spec call `absCall a`. -/
theorem RemoteAttempt_attempt_id_obs (a : state.RemoteAttempt) :
    ∃ x, state.RemoteAttempt.impl.attempt_id a = ok x ∧ x.val = (absCall a).id := ⟨_, rfl, rfl⟩

theorem RemoteAttempt_episode_obs (a : state.RemoteAttempt) :
    ∃ x, state.RemoteAttempt.impl.episode a = ok x ∧ x.val = (absCall a).episode := ⟨_, rfl, rfl⟩

theorem RemoteAttempt_kind_obs (a : state.RemoteAttempt) :
    ∃ x, state.RemoteAttempt.impl.kind a = ok x ∧ absKind x = (absCall a).kind := ⟨_, rfl, rfl⟩

theorem RemoteAttempt_due_ms_obs (a : state.RemoteAttempt) :
    ∃ x, state.RemoteAttempt.impl.due_ms a = ok x ∧ x.val = (absCall a).due := ⟨_, rfl, rfl⟩

theorem RemoteAttempt_window_obs (a : state.RemoteAttempt) :
    ∃ x, state.RemoteAttempt.impl.window a = ok x ∧ absOptions x = (absCall a).options := ⟨_, rfl, rfl⟩

theorem RemoteAttempt_phase_obs (a : state.RemoteAttempt) :
    ∃ x, state.RemoteAttempt.impl.phase a = ok x ∧ absPhase x = (absCall a).phase := ⟨_, rfl, rfl⟩

theorem RemoteAttempt_sequence_obs (a : state.RemoteAttempt) :
    ∃ x, state.RemoteAttempt.impl.sequence a = ok x ∧ x.val = (absCall a).seq := ⟨_, rfl, rfl⟩

theorem RemoteAttempt_rpc_due_ms_obs (a : state.RemoteAttempt) :
    ∃ x, state.RemoteAttempt.impl.rpc_due_ms a = ok x ∧ x.val = (absCall a).rpcDue := ⟨_, rfl, rfl⟩

/-! ## Queries -/

theorem start_slot_kind {p uriOf s} {r : state.SubscriptionState H} (h : Refines p uriOf r s) :
    ∀ a, r.parts.current_start = some a → a.command = .Subscribe := by
  intro a ha
  have := h.starts
  rw [ha] at this
  have hmem : absCall a ∈ s.calls.filter (·.kind == .start) := by rw [this]; simp
  have hk := (List.mem_filter.mp hmem).2
  simp only [absCall, beq_iff_eq] at hk
  cases hc : a.command <;> simp_all [absKind]

theorem stop_slot_kind {p uriOf s} {r : state.SubscriptionState H} (h : Refines p uriOf r s) :
    ∀ a, r.parts.active_stop = some a → a.command = .Unsubscribe := by
  intro a ha
  have := h.stops
  rw [ha] at this
  have hmem : absCall a ∈ s.calls.filter (·.kind == .stop) := by rw [this]; simp
  have hk := (List.mem_filter.mp hmem).2
  simp only [absCall, beq_iff_eq] at hk
  cases hc : a.command <;> simp_all [absKind]

theorem is_live_start_eq (r : (state.SubscriptionState H)) (a : state.RemoteAttempt) :
    state.SubscriptionState.impl.is_live_start r a =
      ok ((absCall a).kind == .start && (absCall a).phase == .live &&
        decide (r.parts.now_ms.val ≤ (absCall a).due) &&
        decide (r.parts.now_ms.val ≤ (absCall a).rpcDue) &&
        ((absCall a).episode == r.parts.episode.val)) := by
  obtain ⟨id, ep, k, due, w, ph, sq, rpc⟩ := a
  unfold state.SubscriptionState.impl.is_live_start
  have hep : decide (ep = r.parts.episode) = (ep.val == r.parts.episode.val) := by
    by_cases he : ep = r.parts.episode
    · simp [he]
    · have : ep.val ≠ r.parts.episode.val := fun hv => he (UScalar.eq_of_val_eq hv)
      simp [he, this]
  cases k <;> cases ph <;> simp [absCall, absKind, absPhase, UScalar.le_equiv, hep]
  rfl

theorem SubscriptionState_live_start_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (r : (state.SubscriptionState H)) (s : State) (h : Refines p uriOf r s) :
    ∃ o, state.SubscriptionState.impl.live_start r = ok o ∧ o.map absCall = currentStart s := by
  have hcs : currentStart s = (r.parts.current_start.map absCall).toList.find?
      (fun c => c.phase == .live && s.now ≤ c.due && s.now ≤ c.rpcDue && c.episode == s.episode) := by
    unfold currentStart
    rw [← h.starts, ← find_start]
    congr 1
    funext c
    simp only [Bool.and_assoc]
  unfold state.SubscriptionState.impl.live_start
  rw [hcs]
  cases hc : r.parts.current_start with
  | none => exact ⟨none, rfl, rfl⟩
  | some a =>
    have hk : (absCall a).kind = .start := by
      rw [absCall_kind, start_slot_kind h a hc]; rfl
    dsimp only
    rw [is_live_start_eq]
    simp only [bind_ok, hk, beq_self_eq_true, Bool.true_and, Option.map_some, Option.toList_some,
      List.find?_cons, List.find?_nil, ← h.now, ← h.episode]
    cases hB : ((absCall a).phase == .live && decide (s.now ≤ (absCall a).due) &&
        decide (s.now ≤ (absCall a).rpcDue) && (absCall a).episode == s.episode) <;>
      simp

theorem SubscriptionState_has_stop_debt_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (r : (state.SubscriptionState H)) (s : State) (h : Refines p uriOf r s) :
    state.SubscriptionState.impl.has_stop_debt r = ok s.debt := by
  unfold state.SubscriptionState.impl.has_stop_debt State.debt
  have hcalls : s.calls.any (·.kind == .stop) = r.parts.active_stop.isSome := by
    rw [any_by_kind, h.stops]
    have : (s.calls.filter (·.kind == .start)).any (·.kind == .stop) = false := by
      rw [h.starts]
      cases hc : r.parts.current_start with
      | none => rfl
      | some a => simp [absCall_kind, start_slot_kind h a hc, absKind]
    rw [this]
    cases hc : r.parts.active_stop with
    | none => rfl
    | some a => simp [absCall_kind, stop_slot_kind h a hc, absKind]
  have hpend : decide (r.parts.stop_debt.pending_stop_count > 0#u32) = !s.pendingStops.isEmpty := by
    have hl := h.pending
    cases hps : s.pendingStops with
    | nil =>
      simp [hps] at hl
      have : ¬ (r.parts.stop_debt.pending_stop_count > 0#u32) := by scalar_tac
      simp [this]
    | cons x xs =>
      simp [hps] at hl
      have : r.parts.stop_debt.pending_stop_count > 0#u32 := by scalar_tac
      simp [this]
  rw [hcalls, h.unresolved, hpend]
  simp [core.option.Option.is_some]

theorem has_stop_debt_eq (r : (state.SubscriptionState H)) :
    state.SubscriptionState.impl.has_stop_debt r =
      ok (r.parts.stop_debt.unresolved || decide (r.parts.stop_debt.pending_stop_count > 0#u32) ||
        r.parts.active_stop.isSome) := by
  simp [state.SubscriptionState.impl.has_stop_debt, core.option.Option.is_some]

theorem live_start_window_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (r : (state.SubscriptionState H)) (s : State) (h : Refines p uriOf r s) :
    ∃ o, state.SubscriptionState.impl.live_start_window r = ok o ∧
      o.map absOptions = (currentStart s).map Call.options := by
  have hcs : currentStart s = (r.parts.current_start.map absCall).toList.find?
      (fun c => c.phase == .live && s.now ≤ c.due && s.now ≤ c.rpcDue && c.episode == s.episode) := by
    unfold currentStart
    rw [← h.starts, ← find_start]
    congr 1
    funext c
    simp only [Bool.and_assoc]
  unfold state.SubscriptionState.impl.live_start_window
  rw [hcs]
  cases hc : r.parts.current_start with
  | none => exact ⟨none, rfl, rfl⟩
  | some a =>
    have hk : (absCall a).kind = .start := by
      rw [absCall_kind, start_slot_kind h a hc]; rfl
    dsimp only
    rw [is_live_start_eq]
    simp only [bind_ok, hk, beq_self_eq_true, Bool.true_and, Option.map_some, Option.toList_some,
      List.find?_cons, List.find?_nil, ← h.now, ← h.episode]
    cases hB : ((absCall a).phase == .live && decide (s.now ≤ (absCall a).due) &&
        decide (s.now ≤ (absCall a).rpcDue) && (absCall a).episode == s.episode) <;>
      simp [absCall]

theorem SubscriptionState_needs_remote_start_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (r : (state.SubscriptionState H)) (s : State) (h : Refines p uriOf r s)
    (policy : relay.TopicPolicy) (hp : PolicyMatches policy p)
    (incoming : (holders.HolderTable H)) (hin : TableAgree p uriOf incoming) :
    state.SubscriptionState.impl.needs_remote_start r policy incoming =
      ok (needsStart p s ((absHolders uriOf incoming).filter fun x => p.usesPeer x.uri)) := by
  let ds : State := { s with holders := absHolders uriOf incoming }
  have hds : ds.demand p = (absHolders uriOf incoming).filter fun x => p.usesPeer x.uri := rfl
  obtain ⟨o, ho, hoEq⟩ := live_start_window_spec p uriOf r s h
  have hdebt := SubscriptionState_has_stop_debt_spec p uriOf r s h
  rw [has_stop_debt_eq] at hdebt
  unfold state.SubscriptionState.impl.needs_remote_start needsStart
  rw [ho, ← hds]
  simp only [bind_ok]
  rw [HolderTable_has_peer_demand_spec p ds uriOf incoming rfl hin]
  cases hcs : currentStart s with
  | some c =>
    cases o with
    | none => simp [hcs] at hoEq
    | some w =>
      simp only [Option.map_some, hcs] at hoEq
      have hw : c.options = absOptions w := (Option.some.inj hoEq).symm
      simp only [bind_ok]
      rw [HolderTable_covers_peer_demand_spec p ds uriOf incoming r.parts.now_ms w rfl hin]
      simp only [bind_ok, has_stop_debt_eq]
      simp only [ok.injEq] at hdebt
      simp only [hdebt, hp.remote, hw, ← h.now]
      cases hX : (alive s.now (absOptions w) && (ds.demand p).all fun x => covers (absOptions w) x.options) <;>
        simp
  | none =>
    cases o with
    | some w => simp [hcs] at hoEq
    | none =>
      simp only [bind_ok]
      rw [h.established]
      cases he : r.parts.established with
      | none =>
        simp only [bind_ok, has_stop_debt_eq]
        simp only [ok.injEq] at hdebt
        simp only [hdebt, hp.remote]
        simp
      | some g =>
        dsimp only
        rw [HolderTable_covers_peer_demand_spec p ds uriOf incoming r.parts.now_ms g rfl hin]
        simp only [bind_ok, has_stop_debt_eq]
        simp only [ok.injEq] at hdebt
        simp only [hdebt, hp.remote, ← h.now]
        cases hX : (alive s.now (absOptions g) && (ds.demand p).all fun x => covers (absOptions g) x.options) <;>
          simp [hX]

theorem SubscriptionState_is_attempt_required_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (r : (state.SubscriptionState H)) (s : State) (h : Refines p uriOf r s)
    (a : state.RemoteAttempt) :
    state.SubscriptionState.impl.is_attempt_required r a = ok (required p s (absCall a)) := by
  have hpd := HolderTable_has_peer_demand_spec p s uriOf r.parts.holders h.holders h.agree
  obtain ⟨id, ep, k, due, w, ph, sq, rpc⟩ := a
  have hep : decide (ep = r.parts.episode) = (ep.val == s.episode) := by
    rw [h.episode]
    by_cases he : ep = r.parts.episode
    · simp [he]
    · have : ep.val ≠ r.parts.episode.val := fun hv => he (UScalar.eq_of_val_eq hv)
      simp [he, this]
  have hl : (Phase.live != Phase.superseded) = true := by decide
  have ht : (Phase.timedOut != Phase.superseded) = true := by decide
  have hq : (Phase.queued != Phase.superseded) = true := by decide
  unfold state.SubscriptionState.impl.is_attempt_required required
  cases k <;> cases ph <;> simp [hpd, hep, absCall, absKind, absPhase, hl, ht, hq]

theorem SubscriptionState_plan_attempt_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (r : (state.SubscriptionState H)) (s : State) (h : Refines p uriOf r s)
    (kind : relay.RelayKind) (timing : state.AttemptTiming) (w : expiry.ExpiryWindow)
    (ht : timing.timeout_ms.val = p.timeout) (hr : timing.rpc_deadline_ms.val = p.rpcDeadline) :
    ∃ out, state.SubscriptionState.impl.plan_attempt r kind timing w = ok out ∧
      (out = none ↔ r.parts.now_ms.val + timing.timeout_ms.val > U64.max ∨
        r.parts.now_ms.val + timing.rpc_deadline_ms.val > U64.max) ∧
      ∀ a, out = some a →
        absCall a = newCall p s (absKind kind) (absOptions w) := by
  unfold state.SubscriptionState.impl.plan_attempt newCall
  simp only [lift, bind_ok]
  have h1s := U64.checked_add_bv_spec r.parts.now_ms timing.timeout_ms
  have h2s := U64.checked_add_bv_spec r.parts.now_ms timing.rpc_deadline_ms
  cases h1 : U64.checked_add r.parts.now_ms timing.timeout_ms with
  | none =>
    rw [h1] at h1s
    exact ⟨none, rfl, by simp [h1s], fun _ hh => by cases hh⟩
  | some due =>
    rw [h1] at h1s
    obtain ⟨hdueLe, hdue, _⟩ := h1s
    cases h2 : U64.checked_add r.parts.now_ms timing.rpc_deadline_ms with
    | none =>
      rw [h2] at h2s
      exact ⟨none, rfl, by simp [h2s], fun _ hh => by cases hh⟩
    | some rdue =>
      rw [h2] at h2s
      obtain ⟨hrdueLe, hrdue, _⟩ := h2s
      refine ⟨_, rfl, ⟨fun hh => (by cases hh), fun hh => (by omega)⟩, ?_⟩
      intro a ha
      cases ha
      simp [absCall, absPhase, ← h.now, ← h.next, ← h.episode, ← h.seq, ← ht, ← hr, hdue, hrdue]

private theorem active_stop_open_eq {p : Policy} {uriOf : Std.U64 → Uri}
    {r : (state.SubscriptionState H)} {s : State} (h : Refines p uriOf r s) :
    s.calls.any (fun c => c.kind == .stop && c.phase != .superseded) =
      r.parts.active_stop.any (fun a => absPhase a.lifecycle != .superseded) := by
  rw [any_by_kind, h.starts, h.stops]
  have : ((r.parts.current_start.map absCall).toList.any
      fun c => c.kind == .stop && c.phase != .superseded) = false := by
    cases hc : r.parts.current_start with
    | none => rfl
    | some a => simp [absCall_kind, start_slot_kind h a hc, absKind]
  rw [this]
  cases hc : r.parts.active_stop with
  | none => rfl
  | some a => simp [stop_slot_kind h a hc, absKind, absCall]

theorem SubscriptionState_is_leave_stop_due_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (hinj : Function.Injective uriOf) (r : (state.SubscriptionState H)) (s : State)
    (h : Refines p uriOf r s) (policy : relay.TopicPolicy) (hp : PolicyMatches policy p)
    (key : Std.U64) (lease_alive : Bool)
    (hlease : lease_alive = s.leases.any (alive s.now ·.options)) :
    state.SubscriptionState.impl.is_leave_stop_due r policy key lease_alive =
      ok (leaveDue p s (uriOf key)) := by
  have hopen := active_stop_open_eq h
  unfold state.SubscriptionState.impl.is_leave_stop_due
  cases hc : r.parts.active_stop with
  | none =>
    cases lease_alive <;> simp <;>
      · apply HolderTable_is_leave_stop_due_spec p s uriOf hinj r.parts.holders policy key _
          h.holders h.agree hp
        rw [hopen, hc, ← hlease]; rfl
  | some a =>
    cases ha : a.lifecycle <;> cases lease_alive <;> simp [ha] <;>
      · apply HolderTable_is_leave_stop_due_spec p s uriOf hinj r.parts.holders policy key _
          h.holders h.agree hp
        rw [hopen, hc, ← hlease]; simp [absPhase, ha, bne]

/-- The full departure stop decision written out against the frozen spec's `leaveKey`
predicate for both peer-dependent and direct callers (no `p.usesPeer` precondition). -/
theorem SubscriptionState_is_leave_stop_due_refines (p : Policy) (uriOf : Std.U64 → Uri)
    (hinj : Function.Injective uriOf) (r : (state.SubscriptionState H)) (s : State)
    (h : Refines p uriOf r s) (policy : relay.TopicPolicy) (hp : PolicyMatches policy p)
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
          !s.calls.any (fun c => c.kind == .stop && c.phase != .superseded)) := by
  rw [SubscriptionState_is_leave_stop_due_spec p uriOf hinj r s h policy hp key lease_alive hlease,
    leaveDue_eq_spec]

/-- Direct bridge from `SubscriptionState::is_leave_stop_due` to spec `leaveKey` without
any peer-use precondition. -/
theorem SubscriptionState_is_leave_stop_due_leaveKey (p : Policy) (uriOf : Std.U64 → Uri)
    (hinj : Function.Injective uriOf) (r : (state.SubscriptionState H)) (s : State)
    (h : Refines p uriOf r s) (policy : relay.TopicPolicy) (hp : PolicyMatches policy p)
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
  ⟨leaveDue p s (uriOf key),
    SubscriptionState_is_leave_stop_due_spec p uriOf hinj r s h policy hp key lease_alive hlease,
    leaveKey_uses_leaveDue p s (uriOf key) htopic hends⟩

theorem SubscriptionState_is_expiry_stop_due_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (r : (state.SubscriptionState H)) (s : State) (h : Refines p uriOf r s)
    (policy : relay.TopicPolicy) (hp : PolicyMatches policy p) (now_ms : Std.U64)
    (lease_alive : Bool) (hlease : lease_alive = s.leases.any (alive now_ms.val ·.options)) :
    state.SubscriptionState.impl.is_expiry_stop_due r policy now_ms lease_alive =
      ok (expiryStopDue p s now_ms.val) := by
  have hopen := active_stop_open_eq h
  unfold state.SubscriptionState.impl.is_expiry_stop_due expiryStopDue
  rw [HolderTable_is_empty_spec uriOf, HolderTable_has_alive_holder_spec uriOf, hopen, ← h.holders,
    ← hp.version, ← hp.remote, ← hlease]
  cases hc : r.parts.active_stop with
  | none => cases policy.version <;> simp [absVersion]
  | some a => cases ha : a.lifecycle <;> cases policy.version <;> simp [absVersion, absPhase, ha]

/-! ## Transitions -/

theorem SubscriptionState_apply_fanout_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (r : (state.SubscriptionState H)) (s : State) (h : Refines p uriOf r s)
    (rel : relay.TopicRelation) (granted : expiry.ExpiryWindow) (id : Nat) :
    ∃ r', state.SubscriptionState.impl.apply_fanout r rel granted = ok r' ∧
      Refines p uriOf r' (fanout p s (absRelation rel) (absOptions granted) id) := by
  obtain ⟨ht, hht, hhtEq, hhtAgree⟩ := HolderTable_set_peer_status_spec p uriOf r.parts.holders rel h.agree
  obtain ⟨hnow, hhold, _, hrs, hest, hprom, hep, hnext, hstarts, hstops, hunres, hpend, hconf, hcmd,
    hfail, hrp, hseq, hpseq⟩ := h
  unfold state.SubscriptionState.impl.apply_fanout
  rw [hht]
  simp only [bind_ok]
  cases rel <;> simp only [bind_ok, ↓reduceIte, Bool.false_eq_true] <;>
    refine ⟨_, rfl, ?_⟩ <;> constructor <;>
    simp [fanout, setAll, persist, State.lastStopConfirmed, absRelation, hnow, hhold, hhtEq, hhtAgree,
      hrs, hest, hprom, hep, hnext, hstarts, hstops, hunres, hpend, hcmd, hfail, hrp, hseq, hpseq] <;>
    simpa [State.lastStopConfirmed] using hconf

theorem time_out_slot_spec (p : Policy) (o : Option state.RemoteAttempt) (version : relay.RelayVersion)
    (now_ms id : Std.U64) (hv : absVersion version = p.version) :
    ∃ o', state.time_out_slot o version now_ms id = ok o' ∧
      (o'.map absCall).toList = (o.map absCall).toList.map (timeout p now_ms.val id.val) := by
  cases o with
  | none => exact ⟨none, rfl, rfl⟩
  | some a =>
    obtain ⟨a', ha', ha'Eq⟩ := RemoteAttempt_time_out_spec p a version now_ms id hv
    exact ⟨some a', by simp [state.time_out_slot, ha'], by simp [ha'Eq]⟩

theorem timeout_kind (p : Policy) (now id : Nat) (c : Call) : (timeout p now id c).kind = c.kind := by
  unfold timeout; split <;> rfl

theorem SubscriptionState_fire_timer_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (r : (state.SubscriptionState H)) (s : State) (h : Refines p uriOf r s)
    (version : relay.RelayVersion) (hv : absVersion version = p.version) (attempt_id : Std.U64) :
    ∃ r', state.SubscriptionState.impl.fire_timer r version attempt_id = ok r' ∧
      Refines p uriOf r' (step p s (.timer attempt_id.val)) := by
  obtain ⟨o1, ho1, ho1Eq⟩ := time_out_slot_spec p r.parts.current_start version r.parts.now_ms attempt_id hv
  obtain ⟨o2, ho2, ho2Eq⟩ := time_out_slot_spec p r.parts.active_stop version r.parts.now_ms attempt_id hv
  unfold state.SubscriptionState.impl.fire_timer
  simp only [core.option.Option.take]
  simp [ho1, ho2]
  obtain ⟨hnow, hhold, hagree, hrs, hest, hprom, hep, hnext, hstarts, hstops, hunres, hpend, hconf, hcmd,
    hfail, hrp, hseq, hpseq⟩ := h
  constructor <;> simp only [step] <;> try assumption
  · rw [filter_kind_map _ _ (timeout_kind p _ _), hstarts, ho1Eq, hnow]
  · rw [filter_kind_map _ _ (timeout_kind p _ _), hstops, ho2Eq, hnow]

theorem queue_slot_spec (p : Policy) (o : Option state.RemoteAttempt) (id : Std.U64) :
    ∃ o', state.queue_slot o id = ok o' ∧
      (o'.map absCall).toList = (o.map absCall).toList.map (fun c =>
        if c.id == id.val && c.phase == .timedOut then { c with phase := .queued } else c) := by
  cases o with
  | none => exact ⟨none, rfl, rfl⟩
  | some a =>
    obtain ⟨a', ha', ha'Eq⟩ := RemoteAttempt_queue_spec p a id { calls := [absCall a] } rfl
    refine ⟨some a', by simp [state.queue_slot, ha'], ?_⟩
    simp only [step, List.map_cons, List.map_nil] at ha'Eq
    simp [← (List.cons.inj ha'Eq).1]

theorem SubscriptionState_queue_retry_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (r : (state.SubscriptionState H)) (s : State) (h : Refines p uriOf r s) (attempt_id : Std.U64) :
    ∃ r', state.SubscriptionState.impl.queue_retry r attempt_id = ok r' ∧
      Refines p uriOf r' (step p s (.queue attempt_id.val)) := by
  obtain ⟨o1, ho1, ho1Eq⟩ := queue_slot_spec p r.parts.current_start attempt_id
  obtain ⟨o2, ho2, ho2Eq⟩ := queue_slot_spec p r.parts.active_stop attempt_id
  unfold state.SubscriptionState.impl.queue_retry
  simp only [core.option.Option.take]
  simp [ho1, ho2]
  have hkind : ∀ c : Call, (if c.id == attempt_id.val && c.phase == .timedOut
      then { c with phase := .queued } else c).kind = c.kind := by
    intro c; split <;> rfl
  obtain ⟨hnow, hhold, hagree, hrs, hest, hprom, hep, hnext, hstarts, hstops, hunres, hpend, hconf, hcmd,
    hfail, hrp, hseq, hpseq⟩ := h
  constructor <;> simp only [step] <;> try assumption
  · rw [filter_kind_map _ _ hkind, hstarts, ho1Eq]
  · rw [filter_kind_map _ _ hkind, hstops, ho2Eq]

theorem SubscriptionState_reset_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (r : (state.SubscriptionState H)) (s : State) (h : Refines p uriOf r s) (code : Std.U16) :
    let caller : state.ResetCaller := if code.val = 0 then .Service else .Other
    ∃ res r', state.SubscriptionState.impl.reset r caller = ok (res, r') ∧
      match res with
      | .Ok () => Refines p uriOf r' (step p s (.reset (UInt16.ofNat code.val))) ∧
          r'.parts.episode.val = r.parts.episode.val + 1
      | .Err .PermissionDenied => code.val ≠ 0 ∧ r' = r ∧
          Refines p uriOf r' (step p s (.reset (UInt16.ofNat code.val)))
      | .Err .EpisodeExhausted => code.val = 0 ∧ r.parts.episode.val = U64.max ∧ r' = r := by
  intro caller
  have hcode : (UInt16.ofNat code.val == 0) = decide (code.val = 0) := by
    have hlt : code.val < 65536 := by scalar_tac
    by_cases hz : code.val = 0
    · simp [hz]
    · have : UInt16.ofNat code.val ≠ 0 := by
        intro he
        have := congrArg UInt16.toNat he
        simp [Nat.mod_eq_of_lt hlt] at this
        exact hz this
      simp [hz, this]
  obtain ⟨hnow, hhold, hagree, hrs, hest, hprom, hep, hnext, hstarts, hstops, hunres, hpend, hconf, hcmd,
    hfail, hrp, hseq, hpseq⟩ := h
  by_cases hz : code.val = 0
  · simp only [caller, hz, ↓reduceIte]
    unfold state.SubscriptionState.impl.reset
    simp only [lift, bind_ok, ↓reduceIte]
    have hadds := U64.checked_add_bv_spec r.parts.episode 1#u64
    cases hadd : U64.checked_add r.parts.episode 1#u64 with
    | none =>
      rw [hadd] at hadds
      refine ⟨_, _, rfl, by simp, ?_, rfl⟩
      have : (1#u64).val = 1 := by decide
      scalar_tac
    | some ep' =>
      rw [hadd] at hadds
      obtain ⟨hle, hep', _⟩ := hadds
      obtain ⟨t, ht, htAbs, htAgree⟩ := HolderTable_new_spec (H := H) uriOf
      simp only [ht, bind_ok, expiry.ExpiryWindow.impl.unbounded, expiry.StopDebt.impl.cleared]
      refine ⟨_, _, rfl, ?_, by simpa using hep'⟩
      simp only [step, Subscription.reset]
      constructor <;> simp [hnow, htAbs, htAgree, hep, hep', hnext, hcmd, hseq, hpseq, absRelation,
        absOptions, State.lastStopConfirmed]
  · simp only [caller, hz, ↓reduceIte]
    unfold state.SubscriptionState.impl.reset
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, _, rfl, hz, rfl, ?_⟩
    simp only [step, hcode, hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hnow, hhold, hagree, hrs, hest, hprom, hep, hnext, hstarts, hstops, hunres, hpend, hconf, hcmd,
      hfail, hrp, hseq, hpseq⟩

/-- The ending predicate inside spec `ageAll` at `now`. -/
def endedAt (now : Nat) (c : Call) : Bool := c.phase == .superseded && decide (now > c.due)

theorem age_slot_spec (o : Option state.RemoteAttempt) (t : Std.U64) :
    ∃ o' e, state.age_slot o t = ok (o', e) ∧
      (o'.map absCall).toList = (o.map absCall).toList.filter (fun c => !endedAt t.val c) ∧
      e = (o.map absCall).toList.any (endedAt t.val) := by
  cases o with
  | none => exact ⟨none, false, rfl, rfl, rfl⟩
  | some a =>
    unfold state.age_slot
    simp only [RemoteAttempt_has_ended_spec, bind_ok]
    cases hb : ((absCall a).phase == .superseded && decide (t.val > (absCall a).due))
    · refine ⟨some a, false, by simp, ?_, ?_⟩ <;>
        simp only [Option.map_some, Option.toList_some, List.filter_cons, List.filter_nil,
          List.any_cons, List.any_nil, endedAt, hb, Bool.not_false, ↓reduceIte, Bool.false_or]
    · refine ⟨none, true, by simp, ?_, ?_⟩ <;>
        simp only [Option.map_some, Option.map_none, Option.toList_some, Option.toList_none,
          List.filter_cons, List.filter_nil, List.any_cons, List.any_nil, endedAt, hb, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, Bool.or_false]

/-- `age` refines spec `ageAll` at `max target s.now`, the instant spec `step (.tick target)` uses,
so the clock never runs backwards. When no expiry stop is owed at that instant, `age` is the whole
tick. When one is owed, spec `advance` also issues it, which is why the caller must ask
`is_expiry_stop_due` first. -/
theorem SubscriptionState_age_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (r : (state.SubscriptionState H)) (s : State) (h : Refines p uriOf r s) (target : Std.U64) :
    ∃ r', state.SubscriptionState.impl.age r target = ok r' ∧
      Refines p uriOf r' (ageAll p s (max target.val s.now)) ∧
      (expiryStopDue p s (max target.val s.now) = false →
        Refines p uriOf r' (step p s (.tick target.val))) := by
  obtain ⟨t, htdef⟩ : ∃ t, t = if target > r.parts.now_ms then target else r.parts.now_ms := ⟨_, rfl⟩
  have hclamp : (if target > r.parts.now_ms then ok target else ok r.parts.now_ms : Result Std.U64) =
      ok t := by rw [htdef]; split <;> rfl
  have htval : max target.val s.now = t.val := by
    rw [htdef, h.now]; split <;> scalar_tac
  rw [htval]
  suffices hmain : ∃ r', state.SubscriptionState.impl.age r target = ok r' ∧
      Refines p uriOf r' (ageAll p s t.val) by
    obtain ⟨r', hr', href⟩ := hmain
    refine ⟨r', hr', href, fun hdue => ?_⟩
    simpa only [step, advance, htval, hdue, Bool.false_eq_true, ↓reduceIte] using href
  obtain ⟨ht, hht, hhtEq, hhtAgreeAll⟩ := HolderTable_expire_spec uriOf r.parts.holders t
  have hhtAgree := hhtAgreeAll p h.agree
  let sS : State := { s with holders := absHolders uriOf ht }
  have hpd := HolderTable_has_peer_demand_spec p sS uriOf ht rfl hhtAgree
  have hsurv : s.holders.filter (alive t.val ·.options) = absHolders uriOf ht := by
    rw [h.holders, hhtEq]
  have hdem : (persist p s (s.holders.filter (alive t.val ·.options))).demand p = sS.demand p := by
    simp [persist, State.demand, hsurv, sS]
  -- The spec intermediate state after persisting survivors and retiring starts.
  let T := retire p (persist p s (s.holders.filter (alive t.val ·.options)))
  have hTstarts : T.calls.filter (·.kind == .start) =
      if (sS.demand p).isEmpty then [] else (r.parts.current_start.map absCall).toList := by
    by_cases hd : (sS.demand p).isEmpty = true
    · simp only [T, retire]; rw [hdem]; simp only [hd, ↓reduceIte, persist]
      exact filter_start_stop s.calls
    · simp only [T, retire]; rw [hdem]; simp only [hd, Bool.false_eq_true, ↓reduceIte, persist]
      exact h.starts
  have hTstops : T.calls.filter (·.kind == .stop) = (r.parts.active_stop.map absCall).toList := by
    by_cases hd : (sS.demand p).isEmpty = true
    · simp only [T, retire]; rw [hdem]; simp only [hd, ↓reduceIte, persist]
      rw [filter_stop_stop]; exact h.stops
    · simp only [T, retire]; rw [hdem]; simp only [hd, Bool.false_eq_true, ↓reduceIte, persist]
      exact h.stops
  have hT : T.holders = absHolders uriOf ht ∧ T.remoteStatus = s.remoteStatus ∧
      T.established = s.established ∧ T.promised = s.promised ∧ T.unresolved = s.unresolved ∧
      T.episode = s.episode ∧ T.next = s.next ∧ T.pendingStops = s.pendingStops ∧
      T.latestStopCmd = s.latestStopCmd ∧ T.settledStops = s.settledStops ∧ T.nextCmd = s.nextCmd ∧
      T.failed = s.failed ∧ T.remotePending = s.remotePending ∧ T.seq = s.seq ∧
      T.peerSeq = s.peerSeq := by
    simp only [T, retire]
    rw [hdem]
    split <;> simp [persist, hsurv]
  obtain ⟨hTh, hTrs, hTest, hTprom, hTunres, hTep, hTnext, hTpend, hTlatest, hTsettled, hTcmd,
    hTfail, hTrp, hTseq, hTpseq⟩ := hT
  have hage : ageAll p s t.val =
      { T with
        now := t.val
        unresolved := T.unresolved || T.calls.any (endedAt t.val)
        calls := T.calls.filter (fun c => !endedAt t.val c)
        established := T.established.filter (alive t.val)
        leases := T.leases.filter (alive t.val ·.options)
        remoteStatus :=
          if T.remoteStatus == .active && !alive t.val T.promised then .off else T.remoteStatus
        peer := T.peer.filter (alive t.val) } := rfl
  obtain ⟨o2, e2, ho2, ho2Eq, he2⟩ := age_slot_spec r.parts.active_stop t
  have hstopsEnd : ((T.calls.filter fun c => !endedAt t.val c).filter (·.kind == .stop)) =
      (o2.map absCall).toList := by
    rw [filter_kind_comm, hTstops, ho2Eq]
  obtain ⟨hnow, hhold, hagree, hrs, hest, hprom, hep, hnext, hstarts, hstops, hunres, hpend, hconf, hcmd,
    hfail, hrp, hseq, hpseq⟩ := h
  have hconf' : T.lastStopConfirmed = r.parts.stop_debt.latest_confirmed := by
    rw [← hconf]; simp [State.lastStopConfirmed, hTlatest, hTsettled]
  unfold state.SubscriptionState.impl.age
  simp only [hclamp, hht, bind_ok, core.option.Option.take]
  have hconf2 : T.latestStopCmd.any T.settledStops.contains = r.parts.stop_debt.latest_confirmed := by
    rw [hTlatest, hTsettled]; exact hconf
  have hfinish : ∀ (o1 : Option state.RemoteAttempt) (e1 : Bool),
      ((T.calls.filter fun c => !endedAt t.val c).filter (·.kind == .start)) = (o1.map absCall).toList →
      T.calls.any (endedAt t.val) = (e1 || e2) →
      ∀ (rs' : relay.TopicRelation) (est' : Option expiry.ExpiryWindow),
      absRelation rs' = (if T.remoteStatus == .active && !alive t.val T.promised then .off else T.remoteStatus) →
      est'.map absOptions = T.established.filter (alive t.val) →
      Refines p uriOf
        { parts := { r.parts with now_ms := t, holders := ht, remote_status := rs', established := est', current_start := o1, active_stop := o2, stop_debt := { r.parts.stop_debt with unresolved := r.parts.stop_debt.unresolved || (e1 || e2) } } }
        (ageAll p s t.val) := by
    intro o1 e1 hst hany rs' est' hrs'' hest''
    rw [hage]
    exact { now := rfl, holders := hTh, agree := hhtAgree, remoteStatus := hrs''.symm,
            established := hest''.symm, promised := by simp [hTprom, hprom], episode := by simp [hTep, hep],
            next := by simp [hTnext, hnext], starts := hst, stops := hstopsEnd,
            unresolved := by simp [hTunres, hunres, hany], pending := by simp [hTpend, hpend],
            confirmed := by simpa [State.lastStopConfirmed] using hconf2,
            nextCmd := by simp [hTcmd, hcmd], failed := by simp [hTfail, hfail],
            remotePending := by simp [hTrp, hrp], seq := by simp [hTseq, hseq],
            peerSeq := by simp [hTpseq, hpseq] }
  have hrsT : T.remoteStatus = absRelation r.parts.remote_status := by rw [hTrs, hrs]
  have hpromT : T.promised = absOptions r.parts.promised := by rw [hTprom, hprom]
  have hestT : T.established = r.parts.established.map absOptions := by rw [hTest, hest]
  have hslots : ∃ o1 e1, state.age_slot (if (sS.demand p).isEmpty then none else r.parts.current_start) t =
        ok (o1, e1) ∧
      ((T.calls.filter fun c => !endedAt t.val c).filter (·.kind == .start)) = (o1.map absCall).toList ∧
      T.calls.any (endedAt t.val) = (e1 || e2) := by
    obtain ⟨o1, e1, ho1, ho1Eq, he1⟩ :=
      age_slot_spec (if (sS.demand p).isEmpty then none else r.parts.current_start) t
    refine ⟨o1, e1, ho1, ?_, ?_⟩
    · rw [filter_kind_comm, hTstarts, ho1Eq]; split <;> rfl
    · rw [any_by_kind, he1, he2, hTstarts, hTstops]; split <;> rfl
  obtain ⟨o1, e1, ho1, hst, hany⟩ := hslots
  have hret : (if (!(sS.demand p).isEmpty) = true then ok r.parts.current_start else ok none :
      Result (Option state.RemoteAttempt)) = ok (if (sS.demand p).isEmpty then none else r.parts.current_start) := by
    cases (sS.demand p).isEmpty <;> rfl
  have hfin := hfinish o1 e1 hst hany
  revert ho1 hpd
  generalize (sS.demand p).isEmpty = b
  intro hpd ho1
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at ho1 <;>
    simp [hpd, ho1, ho2, ExpiryWindow_is_alive_spec] <;>
    cases hest' : r.parts.established <;> cases hrs' : r.parts.remote_status <;>
    cases hal : alive t.val (absOptions r.parts.promised) <;>
    simp
  all_goals first
    | (apply hfin <;> simp [hrsT, hpromT, hestT, hest', hrs', hal, absRelation])
    | (split <;> rename_i hg <;> simp only [bind_ok] <;> refine ⟨_, rfl, ?_⟩ <;>
         apply hfin <;> simp [hrsT, hpromT, hestT, hest', hrs', hal, hg, absRelation, Option.filter_some])

/-! ## Preservation of the checked state boundary

No policy, URI map, or refining spec state is needed. A transition can drop a slot or
change its phase. Every surviving slot keeps its command, generation, ID and sequence. -/

private def Retains (before after : Option state.RemoteAttempt) : Prop :=
  ∀ b, after = some b → ∃ a, before = some a ∧ b.command = a.command ∧
    b.generation = a.generation ∧ b.wire_id = a.wire_id ∧ b.transport_sequence = a.transport_sequence

private theorem Retains.some {x : Option state.RemoteAttempt} {a : state.RemoteAttempt}
    (h : Retains x (some a)) : x.isSome = true := by
  obtain ⟨_, he, _⟩ := h a rfl
  simp [he]

private theorem Retains.present {x y : Option state.RemoteAttempt}
    (h : Retains x y) (hy : y.isSome = true) : x.isSome = true := by
  cases y with
  | none => contradiction
  | some => exact h.some

private theorem PartsValid.preserve {p q : state.StateParts H} (v : PartsValid p)
    (ep : q.episode = p.episode) (nx : q.next_attempt_id = p.next_attempt_id)
    (sq : q.sequence = p.sequence) (ps : q.peer_sequence = p.peer_sequence)
    (hs : Retains p.current_start q.current_start) (ht : Retains p.active_stop q.active_stop)
    (hd : q.current_start.isSome = true → (rowsOf q.holders.slots).any (slotHits · .Peer) = true) :
    PartsValid q := by
  constructor
  · intro a ha; obtain ⟨x, hx, hk, _⟩ := hs a ha; exact hk.trans (v.startKind x hx)
  · intro b hb; obtain ⟨x, hx, hk, _⟩ := ht b hb; exact hk.trans (v.stopKind x hx)
  · intro a ha; obtain ⟨x, hx, _, he, _⟩ := hs a ha; rw [he, ep]; exact v.startEpisode x hx
  · intro b hb; obtain ⟨x, hx, _, he, _⟩ := ht b hb; rw [he, ep]; exact v.stopEpisode x hx
  · exact hd
  · intro a ha; obtain ⟨x, hx, _, _, hi, _⟩ := hs a ha; rw [hi, nx]; exact v.startAttemptId x hx
  · intro b hb; obtain ⟨x, hx, _, _, hi, _⟩ := ht b hb; rw [hi, nx]; exact v.stopAttemptId x hx
  · intro a b ha hb
    obtain ⟨x, hx, _, _, hi, _⟩ := hs a ha
    obtain ⟨y, hy, _, _, hj, _⟩ := ht b hb
    rw [hi, hj]; exact v.distinctAttemptId x y hx hy
  · intro a ha; obtain ⟨x, hx, _, _, _, hi⟩ := hs a ha; rw [hi, sq]; exact v.startSequence x hx
  · intro b hb; obtain ⟨x, hx, _, _, _, hi⟩ := ht b hb; rw [hi, sq]; exact v.stopSequence x hx
  · intro a b ha hb
    obtain ⟨x, hx, _, _, _, hi⟩ := hs a ha
    obtain ⟨y, hy, _, _, _, hj⟩ := ht b hb
    rw [hi, hj]; exact v.distinctSequence x y hx hy
  · rw [ps, sq]; exact v.peerSequence

theorem SubscriptionState_new_valid (now_ms : Std.U64) (r : state.SubscriptionState H)
    (h : state.SubscriptionState.impl.new H now_ms = ok r) : PartsValid r.parts := by
  simp only [state.SubscriptionState.impl.new, holders.HolderTable.impl.new,
    expiry.ExpiryWindow.impl.unbounded, expiry.StopDebt.impl.cleared, bind_ok, ok.injEq] at h
  subst r
  constructor <;> simp

private theorem timer_retains (o : Option state.RemoteAttempt) (ver : relay.RelayVersion)
    (t id : Std.U64) : ∃ o', state.time_out_slot o ver t id = ok o' ∧ Retains o o' := by
  cases o with
  | none => exact ⟨none, rfl, by simp [Retains]⟩
  | some a =>
    cases hl : a.lifecycle <;> cases ver <;>
      simp [state.time_out_slot, state.RemoteAttempt.impl.time_out, hl, bind_ok] <;>
      (try split) <;> simp [Retains]

private theorem queue_retains (o : Option state.RemoteAttempt) (id : Std.U64) :
    ∃ o', state.queue_slot o id = ok o' ∧ Retains o o' := by
  cases o with
  | none => exact ⟨none, rfl, by simp [Retains]⟩
  | some a =>
    cases hl : a.lifecycle <;>
      simp [state.queue_slot, state.RemoteAttempt.impl.queue, hl, bind_ok] <;>
      (try split) <;> simp [Retains]

theorem SubscriptionState_fire_timer_preserves_valid (r : state.SubscriptionState H)
    (ver : relay.RelayVersion) (id : Std.U64) (r' : state.SubscriptionState H)
    (v : PartsValid r.parts) (h : state.SubscriptionState.impl.fire_timer r ver id = ok r') :
    PartsValid r'.parts := by
  obtain ⟨_, ha, hs⟩ := timer_retains r.parts.current_start ver r.parts.now_ms id
  obtain ⟨_, hb, ht⟩ := timer_retains r.parts.active_stop ver r.parts.now_ms id
  simp [state.SubscriptionState.impl.fire_timer, core.option.Option.take, ha, hb, bind_ok, ok.injEq] at h
  subst r'
  exact v.preserve rfl rfl rfl rfl hs ht (fun h => v.startDemand (hs.present h))

theorem SubscriptionState_queue_retry_preserves_valid (r : state.SubscriptionState H)
    (id : Std.U64) (r' : state.SubscriptionState H) (v : PartsValid r.parts)
    (h : state.SubscriptionState.impl.queue_retry r id = ok r') : PartsValid r'.parts := by
  obtain ⟨_, ha, hs⟩ := queue_retains r.parts.current_start id
  obtain ⟨_, hb, ht⟩ := queue_retains r.parts.active_stop id
  simp [state.SubscriptionState.impl.queue_retry, core.option.Option.take, ha, hb, bind_ok, ok.injEq] at h
  subst r'
  exact v.preserve rfl rfl rfl rfl hs ht (fun h => v.startDemand (hs.present h))

private theorem set_peer_preserves_has_peer (l : List (Option holders.SubscriberHolder))
    (rel : relay.TopicRelation) :
    (l.map (editP (.SetPeer rel))).any (slotHits · .Peer) = l.any (slotHits · .Peer) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    simp only [List.map_cons, List.any_cons, ih]
    cases o with
    | none => simp [editP, slotHits]
    | some a => cases hp : a.uses_peer <;> simp [hp, editP, slotHits]

theorem SubscriptionState_apply_fanout_preserves_valid (r : state.SubscriptionState H)
    (rel : relay.TopicRelation) (g : expiry.ExpiryWindow) (r' : state.SubscriptionState H)
    (v : PartsValid r.parts) (h : state.SubscriptionState.impl.apply_fanout r rel g = ok r') :
    PartsValid r'.parts := by
  obtain ⟨a, ha, hr⟩ := edit_slots_eq r.parts.holders.slots (.SetPeer rel)
  have hd : r.parts.current_start.isSome = true → (rowsOf a).any (slotHits · .Peer) = true := by
    rw [hr, set_peer_preserves_has_peer]
    exact v.startDemand
  cases rel <;> simp [state.SubscriptionState.impl.apply_fanout,
    holders.HolderTable.impl.set_peer_status, ha] at h <;> subst r' <;>
    exact ⟨v.startKind, v.stopKind, v.startEpisode, v.stopEpisode, hd, v.startAttemptId,
      v.stopAttemptId, v.distinctAttemptId, v.startSequence, v.stopSequence,
      v.distinctSequence, v.peerSequence⟩

theorem SubscriptionState_reset_preserves_valid (r : state.SubscriptionState H)
    (c : state.ResetCaller) (res : core.result.Result Unit state.ResetError)
    (r' : state.SubscriptionState H) (v : PartsValid r.parts)
    (h : state.SubscriptionState.impl.reset r c = ok (res, r')) : PartsValid r'.parts := by
  cases c with
  | Other => simp [state.SubscriptionState.impl.reset] at h; rw [← h.2]; exact v
  | Service =>
    simp only [state.SubscriptionState.impl.reset, bind_ok, lift, ↓reduceIte] at h
    cases he : U64.checked_add r.parts.episode 1#u64 with
    | none => simp [he] at h; rw [← h.2]; exact v
    | some =>
      simp [he, holders.HolderTable.impl.new, expiry.ExpiryWindow.impl.unbounded,
        expiry.StopDebt.impl.cleared] at h
      rw [← h.2]
      constructor <;> first | exact v.peerSequence | simp

private theorem bind_done {α β : Type} {x : Result α} {f : α → Result β} {z : β}
    (h : (do let y ← x; f y) = ok z) : ∃ y, x = ok y ∧ f y = ok z := by
  cases x <;> simp_all

private theorem age_retains (o : Option state.RemoteAttempt) (t : Std.U64) :
    ∃ o' b, state.age_slot o t = ok (o', b) ∧ Retains o o' := by
  cases o with
  | none => exact ⟨none, false, rfl, by simp [Retains]⟩
  | some a =>
    cases hl : a.lifecycle <;>
      simp only [state.age_slot, state.RemoteAttempt.impl.has_ended, hl, bind_ok] <;>
      split <;> exact ⟨_, _, rfl, by simp [Retains]⟩

theorem SubscriptionState_age_preserves_valid (r : state.SubscriptionState H) (target : Std.U64)
    (r' : state.SubscriptionState H) (v : PartsValid r.parts)
    (h : state.SubscriptionState.impl.age r target = ok r') : PartsValid r'.parts := by
  unfold state.SubscriptionState.impl.age at h
  obtain ⟨t, _, h⟩ := bind_done h
  obtain ⟨ht, _, h⟩ := bind_done h
  let peer := (rowsOf ht.slots).any (slotHits · .Peer)
  let kept := if peer then r.parts.current_start else none
  have keep : (if peer then ok r.parts.current_start else ok none : Result _) = ok kept := by
    unfold kept; split <;> rfl
  obtain ⟨a, _, ha, hs⟩ := age_retains kept t
  obtain ⟨b, _, hb, ht'⟩ := age_retains r.parts.active_stop t
  have start : Retains r.parts.current_start a ∧ (a.isSome = true → peer = true) := by
    by_cases hp : peer = true
    · exact ⟨by simpa [kept, hp] using hs, fun _ => hp⟩
    · have he : a.isSome ≠ true := fun h => by simpa [kept, hp] using hs.present h
      cases a <;> simp [Retains] at he ⊢
  simp [core.option.Option.take] at h
  unfold peer at keep
  simp only [holders.HolderTable.impl.has_peer_demand, any_slot_eq, keep, bind_ok] at h
  simp [ha, hb] at h
  obtain ⟨_, _, h⟩ := bind_done h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_done h
  obtain ⟨_, _, h⟩ := bind_done h
  split at h <;> simp only [ok.injEq] at h <;> subst r' <;>
    exact v.preserve rfl rfl rfl rfl start.1 ht' start.2

end UpSubscriptionCore
