-- SPDX-License-Identifier: Apache-2.0
import UpSubscriptionCore.Expiry

/-!
# `holders`: the holder table of capacity `H` against `UPProtocol.Spec.Execution.Subscription`

A table of capacity `H` is `H` cells; `cells t` reads them as optional rows and `absHolders`
keeps the present rows, in order, as the spec's holder list. Every theorem here holds for
every `H : Usize`: the table operations are bounded loops over the cells, and each loop is
proved once by the loop-invariant lemma `loop_inv` (or its pure-fold instance `scan_loop`),
with the per-slot lemmas (`pick_key_spec`, `fold_peer_step`, `drop_key_spec`, ...) as the
step.

Rust caches two per-caller policy facts in each row, `uses_peer` (`Policy.usesPeer`) and
`remote_forwarding` (`Policy.remoteForwarding`). `TableAgree p uriOf t` states that every
cached flag is the spec's value for that caller; every table-producing operation below
preserves it, so the refinement theorems compose across any sequence of table transitions.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Execution UPProtocol.Execution.Subscription

namespace UpSubscriptionCore

/-- The cached policy facts of one row are the spec's values for its caller. -/
structure HolderAgree (p : Policy) (uriOf : Std.U64 → Uri) (h : holders.SubscriberHolder) :
    Prop where
  usesPeer : h.uses_peer = p.usesPeer (uriOf h.caller_key)
  forwarding : h.remote_forwarding = p.remoteForwarding (uriOf h.caller_key)

/-- Every present row of a list of optional rows agrees with the policy. -/
def RowsAgree (p : Policy) (uriOf : Std.U64 → Uri) (l : List (Option holders.SubscriberHolder)) :
    Prop :=
  ∀ s ∈ l, ∀ h : holders.SubscriberHolder, s = some h → HolderAgree p uriOf h

/-- Every row of the table agrees with the policy. -/
def TableAgree {H : Std.Usize} (p : Policy) (uriOf : Std.U64 → Uri) (t : holders.HolderTable H) :
    Prop :=
  RowsAgree p uriOf (cells t)

/-- A Rust `TopicPolicy` carries the spec policy's version, `remote` and `indefinite`. -/
structure PolicyMatches (tp : relay.TopicPolicy) (p : Policy) : Prop where
  version : absVersion tp.version = p.version
  remote : tp.remote = p.remote
  indefinite : tp.indefinite = p.indefinite

/-- The optional rows of a raw cell array. -/
abbrev rowsOf {H : Std.Usize} (a : Array holders.HolderSlot H) : List (Option holders.SubscriberHolder) :=
  a.val.map (·.holder)

/-- The present rows of a list of optional rows, as spec holders. -/
def absRows (uriOf : Std.U64 → Uri) (l : List (Option holders.SubscriberHolder)) : List Holder :=
  l.filterMap (Option.map (absHolder uriOf))

@[simp] theorem absRows_nil (uriOf : Std.U64 → Uri) : absRows uriOf [] = [] := rfl

@[simp] theorem absRows_none (uriOf : Std.U64 → Uri) (l : List (Option holders.SubscriberHolder)) :
    absRows uriOf (none :: l) = absRows uriOf l := rfl

@[simp] theorem absRows_some (uriOf : Std.U64 → Uri) (h : holders.SubscriberHolder)
    (l : List (Option holders.SubscriberHolder)) :
    absRows uriOf (some h :: l) = absHolder uriOf h :: absRows uriOf l := rfl

theorem absHolders_eq {H : Std.Usize} (uriOf : Std.U64 → Uri) (t : holders.HolderTable H) :
    absHolders uriOf t = absRows uriOf (rowsOf t.slots) := rfl

theorem rowsOf_length {H : Std.Usize} (a : Array holders.HolderSlot H) : (rowsOf a).length = H.val := by
  simp

theorem absRows_append (uriOf : Std.U64 → Uri) (a b : List (Option holders.SubscriberHolder)) :
    absRows uriOf (a ++ b) = absRows uriOf a ++ absRows uriOf b := by
  simp [absRows, List.filterMap_append]


theorem take_succ_of_lt {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

theorem rows_get_join {α : Type} (l : List (Option α)) (i : Nat) (h : i < l.length) :
    l[i]?.join = l[i] := by
  rw [List.getElem?_eq_getElem h]; rfl

theorem RowsAgree_append {p : Policy} {uriOf : Std.U64 → Uri} {a b : List (Option holders.SubscriberHolder)} :
    RowsAgree p uriOf (a ++ b) ↔ RowsAgree p uriOf a ∧ RowsAgree p uriOf b := by
  simp only [RowsAgree, List.mem_append]
  constructor
  · intro h; exact ⟨fun s hs => h s (Or.inl hs), fun s hs => h s (Or.inr hs)⟩
  · rintro ⟨ha, hb⟩ s (hs | hs); exacts [ha s hs, hb s hs]

theorem RowsAgree_get {p : Policy} {uriOf : Std.U64 → Uri} {l : List (Option holders.SubscriberHolder)}
    (hl : RowsAgree p uriOf l) (i : Nat) (hi : i < l.length) :
    ∀ h, l[i] = some h → HolderAgree p uriOf h :=
  hl _ (List.getElem_mem hi)

/-! ## Bounded loops

`loop_inv` proves a property of any Aeneas `while index < H` loop from one step lemma: if a
property `P index acc` holds on entry and each iteration below `H` preserves it (moving
`index` to `index + 1`), the loop returns `ok` with the exit property. `scan_loop` is the
special case of a pure fold over the cells. -/

theorem loop_inv {α β : Type} {H : Std.Usize} (L : α → Std.Usize → Result β) (P : Nat → α → Prop)
    (Q : β → Prop)
    (hstep : ∀ acc (i : Std.Usize), i.val < H.val → P i.val acc →
      ∃ acc', L acc i = L acc' (core.num.Usize.saturating_add i 1#usize) ∧ P (i.val + 1) acc')
    (hdone : ∀ acc (i : Std.Usize), ¬ i.val < H.val → P i.val acc → ∃ r, L acc i = ok r ∧ Q r) :
    ∀ (n : Nat) acc (i : Std.Usize), i.val ≤ H.val → H.val - i.val = n → P i.val acc →
      ∃ r, L acc i = ok r ∧ Q r := by
  intro n
  induction n with
  | zero => intro acc i hi hn hp; exact hdone acc i (by omega) hp
  | succ n ih =>
    intro acc i hi hn hp
    have hlt : i.val < H.val := by omega
    obtain ⟨acc', hL, hp'⟩ := hstep acc i hlt hp
    have hs := saturating_succ hlt
    rw [hL]
    exact ih acc' _ (by omega) (by omega) (by rw [hs]; exact hp')

theorem scan_loop {α : Type} {H : Std.Usize} (cs : List (Option holders.SubscriberHolder))
    (hlen : cs.length = H.val) (g : α → Option holders.SubscriberHolder → α)
    (L : α → Std.Usize → Result α)
    (hL : ∀ acc (i : Std.Usize), i.val < H.val →
        L acc i = L (g acc (cs[i.val]?.join)) (core.num.Usize.saturating_add i 1#usize))
    (hD : ∀ acc (i : Std.Usize), ¬ i.val < H.val → L acc i = ok acc) :
    ∀ (n : Nat) acc (i : Std.Usize), i.val ≤ H.val → H.val - i.val = n →
      L acc i = ok ((cs.drop i.val).foldl g acc) := by
  intro n
  induction n with
  | zero =>
    intro acc i hi hn
    rw [hD acc i (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ n ih =>
    intro acc i hi hn
    have hlt : i.val < H.val := by omega
    have hs := saturating_succ hlt
    rw [hL acc i hlt, ih _ _ (by omega) (by omega), hs]
    have hlt' : i.val < cs.length := by omega
    rw [List.drop_eq_getElem_cons hlt', List.foldl_cons, List.getElem?_eq_getElem hlt']
    rfl

/-! ## Slot tests (`any_slot`) -/

/-- The pure question `slot_hits` asks of one slot. -/
def slotHits (o : Option holders.SubscriberHolder) : holders.SlotTest → Bool
  | .Peer => o.any (·.uses_peer)
  | .Alive t => o.any fun h => alive t.val (absOptions h.window)
  | .Other k => o.any (·.caller_key != k)
  | .Uncovered w => o.any fun h => h.uses_peer && !covers (absOptions w) (absOptions h.window)

theorem slot_hits_eq (o : Option holders.SubscriberHolder) (test : holders.SlotTest) :
    holders.slot_hits o test = ok (slotHits o test) := by
  cases test <;> cases o <;>
    simp [holders.slot_hits, holders.slot_hits_keyed, slotHits, holders.is_peer, holders.is_alive_slot, holders.is_other,
      holders.slot_covered, ExpiryWindow_is_alive_spec, ExpiryWindow_covers_spec] <;>
    split_ifs <;>
    first | (simp_all; done) | (simp_all; scalar_tac)

theorem any_slot_loop_step {H : Std.Usize} (slots : Array holders.HolderSlot H) (test : holders.SlotTest)
    (hit : Bool) (i : Std.Usize) (hi : i.val < H.val) :
    holders.any_slot_loop slots test hit i =
      holders.any_slot_loop slots test (hit || slotHits ((rowsOf slots)[i.val]?.join) test)
        (core.num.Usize.saturating_add i 1#usize) := by
  have hi' : i < H := by scalar_tac
  simp only [holders.any_slot_loop, holders.any_slot_loop.body]
  conv_lhs => rw [loop.eq_1]
  simp [hi', slot_at_eq, slot_hits_eq, lift]

theorem any_slot_loop_done {H : Std.Usize} (slots : Array holders.HolderSlot H) (test : holders.SlotTest)
    (hit : Bool) (i : Std.Usize) (hi : ¬ i.val < H.val) :
    holders.any_slot_loop slots test hit i = ok hit := by
  have hi' : ¬ i < H := by scalar_tac
  simp only [holders.any_slot_loop, holders.any_slot_loop.body]
  rw [loop.eq_1]
  simp [hi']

/-- `any_slot` is `List.any` over the cells, for every capacity. -/
theorem any_slot_eq {H : Std.Usize} (slots : Array holders.HolderSlot H) (test : holders.SlotTest) :
    holders.any_slot slots test = ok ((rowsOf slots).any (slotHits · test)) := by
  rw [holders.any_slot, scan_loop (rowsOf slots) (rowsOf_length slots) (fun hit o => hit || slotHits o test)
    (fun acc i => holders.any_slot_loop slots test acc i)
    (fun acc i hi => any_slot_loop_step slots test acc i hi)
    (fun acc i hi => any_slot_loop_done slots test acc i hi) _ false 0#usize (by simp) rfl]
  have h0 : (0#usize).val = 0 := rfl
  rw [h0, List.drop_zero]
  congr 1
  generalize rowsOf slots = l
  suffices h : ∀ b, l.foldl (fun hit o => hit || slotHits o test) b = (b || l.any (slotHits · test)) by
    simpa using h false
  induction l with
  | nil => simp
  | cons x xs ih => intro b; simp [ih, Bool.or_assoc]

/-! ## Rows -/

/-- The sampling predicate over a row's own fields. -/
theorem is_sample_due_eq (h : holders.SubscriberHolder) (version : relay.RelayVersion) (now_ms : Std.U64) :
    holders.SubscriberHolder.impl.is_sample_due h version now_ms =
      ok ((absRelation h.status == .active) &&
        (!h.remote_forwarding || absVersion version == .v3 ||
          (h.last_sample_ms.map (·.val)).all fun t =>
            t + (((absOptions h.window).period).getD 0).toNat ≤ now_ms.val)) := by
  obtain ⟨cid, key, up, rf, st, ⟨we, wp⟩, last⟩ := h
  unfold holders.SubscriberHolder.impl.is_sample_due
  simp only [absOptions]
  cases last with
  | none => cases st <;> cases version <;> simp [absRelation, absVersion]
  | some prev =>
    cases wp with
    | none =>
      have hspec := U64.checked_add_bv_spec prev (UScalar.cast .U64 0#u32)
      have hz : (UScalar.cast .U64 0#u32).val = 0 := by decide
      simp only [lift, bind_ok]
      cases hadd : U64.checked_add prev (UScalar.cast .U64 0#u32) with
      | none => rw [hadd] at hspec; exfalso; scalar_tac
      | some due =>
        rw [hadd] at hspec
        have hsum : due.val = prev.val := by omega
        by_cases hle : due.val ≤ now_ms.val
        · have hle' : prev.val ≤ now_ms.val := by omega
          have hle'' : due ≤ now_ms := by scalar_tac
          cases st <;> cases version <;> simp [hle', hle'', absRelation, absVersion]
        · have hle' : ¬ prev.val ≤ now_ms.val := by omega
          have hle'' : ¬ due ≤ now_ms := by scalar_tac
          cases st <;> cases version <;> simp [hle', hle'', absRelation, absVersion]
    | some pv =>
      have hpv : (UScalar.cast .U64 pv).val = pv.val := by
        have hlt64 : pv.val < 2 ^ UScalarTy.U64.numBits := by simp [UScalarTy.numBits]; scalar_tac
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt64]
      have hper : (UInt32.ofNat pv.val).toNat = pv.val := by
        have : pv.val < 2 ^ 32 := by scalar_tac
        simp
      have hspec := U64.checked_add_bv_spec prev (UScalar.cast .U64 pv)
      simp only [lift, bind_ok, Option.map_some, Option.getD_some, hper]
      cases hadd : U64.checked_add prev (UScalar.cast .U64 pv) with
      | none =>
        rw [hadd] at hspec
        have hnot : ¬ prev.val + pv.val ≤ now_ms.val := by scalar_tac
        cases st <;> cases version <;> simp [hnot, absRelation, absVersion]
      | some due =>
        rw [hadd] at hspec
        have hsum : due.val = prev.val + pv.val := by omega
        by_cases hle : due.val ≤ now_ms.val
        · have hle' : prev.val + pv.val ≤ now_ms.val := by omega
          have hle'' : due ≤ now_ms := by scalar_tac
          cases st <;> cases version <;> simp [hle', hle'', absRelation, absVersion]
        · have hle' : ¬ prev.val + pv.val ≤ now_ms.val := by omega
          have hle'' : ¬ due ≤ now_ms := by scalar_tac
          cases st <;> cases version <;> simp [hle', hle'', absRelation, absVersion]

theorem SubscriberHolder_is_sample_due_spec (p : Policy) (uriOf : Std.U64 → Uri) (s : State)
    (h : holders.SubscriberHolder) (version : relay.RelayVersion) (now_ms : Std.U64)
    (hagree : HolderAgree p uriOf h) (hv : absVersion version = p.version)
    (hrows : s.holders = [absHolder uriOf h]) (hnow : s.now = now_ms.val) :
    ∃ b,
      holders.SubscriberHolder.impl.is_sample_due h version now_ms = ok b ∧
      (sample p s).log = s.log ++ (if b then [Output.sampled h.client_id.val] else []) ∧
      (sample p s).holders =
        [if b then { absHolder uriOf h with last := some now_ms.val } else absHolder uriOf h] := by
  refine ⟨_, is_sample_due_eq h version now_ms, ?_, ?_⟩
  · unfold sample; rw [hrows, hnow]
    simp only [List.filter_cons, List.filter_nil, absHolder]
    rw [← hagree.forwarding, ← hv]
    split_ifs <;> simp_all
  · unfold sample; rw [hrows, hnow]
    simp only [List.map_cons, List.map_nil, absHolder]
    rw [← hagree.forwarding, ← hv]

/-! ## Per-slot steps -/

theorem pick_key_spec (uriOf : Std.U64 → Uri) (hinj : Function.Injective uriOf)
    (acc slot : Option holders.SubscriberHolder) (key : Std.U64) :
    ∃ out,
      holders.pick_key acc slot key = ok out ∧
      out.map (absHolder uriOf) =
        (acc.map (absHolder uriOf) <|>
          ([slot].filterMap (Option.map (absHolder uriOf))).find? (·.uri == uriOf key)) := by
  unfold holders.pick_key
  cases acc with
  | some h => exact ⟨some h, rfl, rfl⟩
  | none =>
    cases slot with
    | none => exact ⟨none, rfl, rfl⟩
    | some h =>
      by_cases hEq : h.caller_key = key
      · exact ⟨some h, by simp [hEq], by simp [absHolder, hEq]⟩
      · have hne : uriOf h.caller_key ≠ uriOf key := fun he => hEq (hinj he)
        exact ⟨none, by simp [hEq], by simp [absHolder, hne]⟩

/-- Option-lifted `mergeOptions` fold over a peer-filtered row list. -/
def foldOptMerge (acc : Option Options) (rows : List Holder) : Option Options :=
  rows.foldl (fun a h => match a with | none => some h.options | some o => some (mergeOptions o h)) acc

theorem foldOptMerge_eq_foldl (rows : List Holder) :
    (match foldOptMerge none rows with
    | none => ({} : Options)
    | some o => o)
    = (match rows with
      | [] => {}
      | h :: hs => hs.foldl mergeOptions h.options) := by
  cases rows with
  | nil => rfl
  | cons h hs =>
    simp only [foldOptMerge, List.foldl_cons]
    have hgen : ∀ (o : Options) (l : List Holder),
        l.foldl (fun a x => match a with | none => some x.options | some prev => some (mergeOptions prev x)) (some o) =
        some (l.foldl mergeOptions o) := by
      intro o l
      induction l generalizing o with
      | nil => rfl
      | cons x xs ih => simp [List.foldl_cons, ih]
    rw [hgen h.options hs]

theorem fold_peer_step (p : Policy) (uriOf : Std.U64 → Uri)
    (acc : Option expiry.ExpiryWindow) (slot : Option holders.SubscriberHolder)
    (hagree : ∀ h, slot = some h → HolderAgree p uriOf h) :
    ∃ acc',
      holders.fold_peer acc slot = ok acc' ∧
      acc'.map absOptions =
        foldOptMerge (acc.map absOptions)
          (([slot].filterMap (Option.map (absHolder uriOf))).filter (fun h => p.usesPeer h.uri)) := by
  unfold holders.fold_peer foldOptMerge
  cases slot with
  | none => exact ⟨acc, by cases acc <;> rfl, by simp⟩
  | some h =>
    have hf := (hagree h rfl).usesPeer
    cases hp : h.uses_peer with
    | false =>
      have hp' : p.usesPeer (uriOf h.caller_key) = false := by rw [← hf, hp]
      exact ⟨acc, by cases acc <;> simp [hp], by simp [absHolder, hp']⟩
    | true =>
      have hp' : p.usesPeer (uriOf h.caller_key) = true := by rw [← hf, hp]
      cases acc with
      | none =>
        exact ⟨some h.window, by simp [hp], by simp [absHolder, hp']⟩
      | some prev =>
        obtain ⟨mw, hmw, hmwEq⟩ := ExpiryWindow_merge_spec prev h.window (absHolder uriOf h) rfl
        exact ⟨some mw, by simp [hp, hmw], by simp [absHolder, hp', hmwEq]⟩

theorem slot_covered_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (slot : Option holders.SubscriberHolder) (shared : expiry.ExpiryWindow)
    (hagree : ∀ h, slot = some h → HolderAgree p uriOf h) :
    holders.slot_covered slot shared =
      ok ((([slot].filterMap (Option.map (absHolder uriOf))).filter (fun h => p.usesPeer h.uri)).all
        fun h => covers (absOptions shared) h.options) := by
  unfold holders.slot_covered
  cases slot with
  | none => simp
  | some h =>
    have hf := (hagree h rfl).usesPeer
    cases hp : h.uses_peer with
    | false =>
      have hp' : p.usesPeer (uriOf h.caller_key) = false := by rw [← hf, hp]
      simp [hp, hp', absHolder]
    | true =>
      have hp' : p.usesPeer (uriOf h.caller_key) = true := by rw [← hf, hp]
      simp only [hp, ↓reduceIte, ExpiryWindow_covers_spec, bind_ok]
      cases hc : covers (absOptions shared) (absOptions h.window) <;> simp [hc, hp', absHolder]

theorem drop_key_spec (uriOf : Std.U64 → Uri) (hinj : Function.Injective uriOf)
    (slot : Option holders.SubscriberHolder) (key : Std.U64) :
    ∃ slot',
      holders.drop_key slot key = ok slot' ∧
      [slot'].filterMap (Option.map (absHolder uriOf)) =
        ([slot].filterMap (Option.map (absHolder uriOf))).filter (·.uri != uriOf key) ∧
      (∀ h, slot' = some h → slot = some h) := by
  unfold holders.drop_key
  cases slot with
  | none => exact ⟨none, rfl, rfl, fun _ h => by cases h⟩
  | some h =>
    by_cases hEq : h.caller_key = key
    · refine ⟨none, by simp [hEq], by simp [absHolder, hEq], fun _ h => by cases h⟩
    · have hne : uriOf h.caller_key ≠ uriOf key := fun he => hEq (hinj he)
      refine ⟨some h, by simp [hEq], by simp [absHolder, hne], fun _ hh => hh⟩

theorem keep_alive_spec (uriOf : Std.U64 → Uri) (slot : Option holders.SubscriberHolder)
    (now_ms : Std.U64) :
    ∃ slot',
      holders.keep_alive slot now_ms = ok slot' ∧
      [slot'].filterMap (Option.map (absHolder uriOf)) =
        ([slot].filterMap (Option.map (absHolder uriOf))).filter (alive now_ms.val ·.options) ∧
      (∀ h, slot' = some h → slot = some h) := by
  unfold holders.keep_alive
  cases slot with
  | none => exact ⟨none, rfl, rfl, fun _ h => by cases h⟩
  | some h =>
    simp only [ExpiryWindow_is_alive_spec, bind_ok]
    cases ha : alive now_ms.val (absOptions h.window) with
    | false => exact ⟨none, by simp, by simp [absHolder, ha], fun _ heq => by cases heq⟩
    | true => exact ⟨some h, by simp, by simp [absHolder, ha], fun _ heq => heq⟩

theorem map_peer_spec (p : Policy) (uriOf : Std.U64 → Uri)
    (slot : Option holders.SubscriberHolder) (r : relay.TopicRelation)
    (hagree : ∀ h, slot = some h → HolderAgree p uriOf h) :
    ∃ slot',
      holders.map_peer slot r = ok slot' ∧
      [slot'].filterMap (Option.map (absHolder uriOf)) =
        ([slot].filterMap (Option.map (absHolder uriOf))).map
          (fun h => { h with status := if p.usesPeer h.uri then absRelation r else h.status }) ∧
      (∀ h, slot' = some h → HolderAgree p uriOf h) := by
  unfold holders.map_peer
  cases slot with
  | none => exact ⟨none, rfl, rfl, fun _ h => by cases h⟩
  | some h =>
    have hag := hagree h rfl
    cases hp : h.uses_peer with
    | false =>
      have hp' : p.usesPeer (uriOf h.caller_key) = false := by rw [← hag.usesPeer, hp]
      exact ⟨some h, by simp [hp], by simp [absHolder, hp'], fun _ hh => by cases hh; exact hag⟩
    | true =>
      have hp' : p.usesPeer (uriOf h.caller_key) = true := by rw [← hag.usesPeer, hp]
      refine ⟨some { h with status := r }, by simp [hp], by simp [absHolder, hp'], ?_⟩
      intro h' hh
      cases hh
      exact ⟨hag.usesPeer, hag.forwarding⟩

/-- The full departure stop decision of spec `leaveKey` for canonical key `k`,
covering both peer-dependent callers (`stopDue`) and v4 direct last holders with an
unstopped live residual peer lease. -/
def leaveDue (p : Policy) (s : State) (k : Uri) : Bool :=
  let member := s.holders.find? (·.uri == k)
  let last := (s.holders.filter (·.uri != k)).isEmpty
  let leaseAlive := s.leases.any (alive s.now ·.options)
  let stopOpen := s.calls.any (fun c => c.kind == .stop && c.phase != .superseded)
  match member with
  | none => false
  | some h =>
    if p.usesPeer h.uri then
      stopDue p h.status true last
    else
      p.version == .v4 && p.remote && last && leaseAlive && !stopOpen

/-- `leaveDue` equals the inline branch inside spec `leaveKey` for every canonical key `k`
(peer-dependent or direct, member or non-member). -/
theorem leaveDue_eq_spec (p : Policy) (s : State) (k : Uri) :
    leaveDue p s k =
      (if p.usesPeer k then
        stopDue p (((s.holders.find? (·.uri == k)).map Holder.status).getD .off)
          (s.holders.find? (·.uri == k)).isSome
          (s.holders.filter (·.uri != k)).isEmpty
      else
        p.version == .v4 && p.remote && (s.holders.find? (·.uri == k)).isSome &&
          (s.holders.filter (·.uri != k)).isEmpty &&
          s.leases.any (alive s.now ·.options) &&
          !s.calls.any (fun c => c.kind == .stop && c.phase != .superseded)) := by
  unfold leaveDue
  cases hm : s.holders.find? (·.uri == k) with
  | none =>
    by_cases hp : p.usesPeer k = true <;> simp [hp, stopDue]
  | some h =>
    have huri : h.uri = k := by
      have hpred := List.find?_some hm
      simpa [beq_iff_eq] using hpred
    simp only [Option.map_some, Option.getD_some, Option.isSome_some, huri]
    by_cases hp : p.usesPeer k = true <;> simp [hp]

/-- `leaveDue` is the exact stop decision inside `leaveKey` for every canonical key `k`
(peer-dependent or direct, member or non-member) on a valid topic and endpoints, without
assuming `p.usesPeer k = true`. -/
theorem leaveKey_uses_leaveDue (p : Policy) (s : State) (k : Uri)
    (htopic : validTopic p.version p.topic = true)
    (hends : (p.remote && !p.endpointsValid) = false) :
    leaveKey p s (some k) =
      (let t := retire p (persist p s (s.holders.filter (·.uri != k)) true)
       let u := if leaveDue p s k then issue p t .stop {} else t
       { u with log := u.log ++ [.ok] }) := by
  rw [leaveDue_eq_spec]
  simp [leaveKey, htopic, hends]


/-! ## Construction, size and lookup -/

theorem HolderTable_new_spec {H : Std.Usize} (uriOf : Std.U64 → Uri) :
    ∃ t, holders.HolderTable.impl.new H = ok t ∧ absHolders uriOf t = [] ∧
      ∀ p, TableAgree p uriOf t := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [absHolders, cells, holders.EMPTY_SLOT]
  · intro p s hs h hh
    simp [cells, holders.EMPTY_SLOT] at hs
    simp_all

theorem HolderTable_default_spec {H : Std.Usize} (uriOf : Std.U64 → Uri) :
    ∃ t, holders.HolderTable.Insts.CoreDefaultDefault.default H = ok t ∧ absHolders uriOf t = [] ∧
      ∀ p, TableAgree p uriOf t :=
  HolderTable_new_spec uriOf

/-- The number of present rows, as a natural number. -/
theorem filterMap_map_length (uriOf : Std.U64 → Uri) :
    ∀ l : List (Option holders.SubscriberHolder),
      (absRows uriOf l).length = (l.filter Option.isSome).length
  | [] => rfl
  | none :: l => by simpa [absRows] using filterMap_map_length uriOf l
  | some _ :: l => by simpa [absRows] using filterMap_map_length uriOf l

theorem len_loop_step {H : Std.Usize} (t : holders.HolderTable H) (count i : Std.Usize)
    (hi : i.val < H.val) :
    holders.HolderTable.impl.len_loop t count i =
      holders.HolderTable.impl.len_loop t
        (if ((rowsOf t.slots)[i.val]?.join).isSome then core.num.Usize.saturating_add count 1#usize
          else count)
        (core.num.Usize.saturating_add i 1#usize) := by
  have hi' : i < H := by scalar_tac
  simp only [holders.HolderTable.impl.len_loop, holders.HolderTable.impl.len_loop.body]
  conv_lhs => rw [loop.eq_1]
  simp only [hi', ite_true, slot_at_eq, bind_ok, lift, core.option.Option.is_some]
  split <;> simp_all

theorem len_loop_done {H : Std.Usize} (t : holders.HolderTable H) (count i : Std.Usize)
    (hi : ¬ i.val < H.val) :
    holders.HolderTable.impl.len_loop t count i = ok count := by
  have hi' : ¬ i < H := by scalar_tac
  simp only [holders.HolderTable.impl.len_loop, holders.HolderTable.impl.len_loop.body]
  rw [loop.eq_1]
  simp [hi']

theorem count_fold_val :
    ∀ (l : List (Option holders.SubscriberHolder)) (c : Std.Usize), c.val + l.length ≤ Usize.max →
      (l.foldl (fun c o => if o.isSome then core.num.Usize.saturating_add c 1#usize else c) c).val =
        c.val + (l.filter Option.isSome).length
  | [], c, _ => by simp
  | o :: l, c, h => by
    simp only [List.foldl_cons, List.length_cons] at h ⊢
    cases o with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, List.filter_cons]
      exact count_fold_val l c (by omega)
    | some x =>
      simp only [Option.isSome_some, ite_true, List.filter_cons]
      have hs : (core.num.Usize.saturating_add c 1#usize).val = c.val + 1 := by
        change (UScalar.saturating_add c 1#usize).val = _
        rw [sat_add_val, UScalar.max_USize_eq]; simp; omega
      rw [count_fold_val l _ (by omega), hs]
      simp; omega

theorem HolderTable_len_spec {H : Std.Usize} (uriOf : Std.U64 → Uri) (table : holders.HolderTable H) :
    ∃ n, holders.HolderTable.impl.len table = ok n ∧ n.val = (absHolders uriOf table).length := by
  have hmax : H.val ≤ Usize.max := by scalar_tac
  have h := scan_loop (rowsOf table.slots) (rowsOf_length table.slots)
    (fun c o => if o.isSome then core.num.Usize.saturating_add c 1#usize else c)
    (fun acc i => holders.HolderTable.impl.len_loop table acc i)
    (fun acc i hi => len_loop_step table acc i hi)
    (fun acc i hi => len_loop_done table acc i hi) _ 0#usize 0#usize (by simp) rfl
  refine ⟨_, h, ?_⟩
  have h0 : (0#usize).val = 0 := rfl
  rw [h0, List.drop_zero, count_fold_val _ _ (by rw [rowsOf_length]; simp; omega), absHolders_eq,
    filterMap_map_length]
  simp

theorem HolderTable_is_empty_spec {H : Std.Usize} (uriOf : Std.U64 → Uri) (table : holders.HolderTable H) :
    holders.HolderTable.impl.is_empty table = ok (absHolders uriOf table).isEmpty := by
  obtain ⟨n, hn, hv⟩ := HolderTable_len_spec uriOf table
  simp only [holders.HolderTable.impl.is_empty, hn, bind_ok]
  congr 1
  by_cases h0 : n = 0#usize
  · subst h0
    have hl : (absHolders uriOf table).length = 0 := by rw [← hv]; rfl
    rw [List.length_eq_zero_iff] at hl
    simp [hl]
  · have hl : (absHolders uriOf table).length ≠ 0 := by
      intro hz; apply h0; scalar_tac
    have hne : (absHolders uriOf table).isEmpty = false := by
      cases hc : absHolders uriOf table with
      | nil => rw [hc] at hl; simp at hl
      | cons _ _ => rfl
    simp [h0, hne]

/-- The pure accumulator step of `pick_key`. -/
def pickP (key : Std.U64) (acc : Option holders.SubscriberHolder) (o : Option holders.SubscriberHolder) :
    Option holders.SubscriberHolder :=
  match acc with
  | some h => some h
  | none => o.filter (·.caller_key == key)

theorem pick_key_eq (acc o : Option holders.SubscriberHolder) (key : Std.U64) :
    holders.pick_key acc o key = ok (pickP key acc o) := by
  unfold holders.pick_key pickP
  cases acc with
  | some a => rfl
  | none =>
    cases o with
    | none => rfl
    | some h =>
      by_cases hk : h.caller_key = key
      · subst hk; simp [Option.filter]
      · simp [hk, Option.filter_some]

theorem find_loop_step {H : Std.Usize} (t : holders.HolderTable H) (key : Std.U64)
    (found : Option holders.SubscriberHolder) (i : Std.Usize) (hi : i.val < H.val) :
    holders.HolderTable.impl.find_loop t key found i =
      holders.HolderTable.impl.find_loop t key (pickP key found ((rowsOf t.slots)[i.val]?.join))
        (core.num.Usize.saturating_add i 1#usize) := by
  have hi' : i < H := by scalar_tac
  simp only [holders.HolderTable.impl.find_loop, holders.HolderTable.impl.find_loop.body]
  conv_lhs => rw [loop.eq_1]
  simp [hi', slot_at_eq, pick_key_eq, lift]

theorem find_loop_done {H : Std.Usize} (t : holders.HolderTable H) (key : Std.U64)
    (found : Option holders.SubscriberHolder) (i : Std.Usize) (hi : ¬ i.val < H.val) :
    holders.HolderTable.impl.find_loop t key found i = ok found := by
  have hi' : ¬ i < H := by scalar_tac
  simp only [holders.HolderTable.impl.find_loop, holders.HolderTable.impl.find_loop.body]
  rw [loop.eq_1]
  simp [hi']

theorem pick_fold (uriOf : Std.U64 → Uri) (hinj : Function.Injective uriOf) (key : Std.U64) :
    ∀ (l : List (Option holders.SubscriberHolder)) (acc : Option holders.SubscriberHolder),
      (l.foldl (pickP key) acc).map (absHolder uriOf) =
        ((acc.map (absHolder uriOf)).or ((absRows uriOf l).find? (·.uri == uriOf key))) ∧
      (∀ h, l.foldl (pickP key) acc = some h → acc = some h ∨ some h ∈ l)
  | [], acc => by simp
  | o :: l, acc => by
    obtain ⟨ih1, ih2⟩ := pick_fold uriOf hinj key l (pickP key acc o)
    simp only [List.foldl_cons]
    refine ⟨?_, ?_⟩
    · rw [ih1]
      cases acc with
      | some h => simp [pickP]
      | none =>
        cases o with
        | none => simp [pickP]
        | some h =>
          by_cases hk : h.caller_key = key
          · simp [pickP, absHolder, hk, Option.filter_some]
          · have hne : uriOf h.caller_key ≠ uriOf key := fun he => hk (hinj he)
            simp [pickP, absHolder, hk, hne, Option.filter_some]
    · intro h hh
      rcases ih2 h hh with h1 | h1
      · cases acc with
        | some a => left; simpa [pickP] using h1
        | none =>
          right
          cases o with
          | none => simp [pickP] at h1
          | some x =>
            simp only [pickP, Option.filter_some] at h1
            split_ifs at h1; simp_all
      · right; exact List.mem_cons_of_mem _ h1

theorem HolderTable_find_spec {H : Std.Usize} (uriOf : Std.U64 → Uri) (hinj : Function.Injective uriOf)
    (table : holders.HolderTable H) (key : Std.U64) :
    ∃ found,
      holders.HolderTable.impl.find table key = ok found ∧
      found.map (absHolder uriOf) = (absHolders uriOf table).find? (·.uri == uriOf key) ∧
      (∀ h, found = some h → some h ∈ cells table) := by
  have h := scan_loop (rowsOf table.slots) (rowsOf_length table.slots) (pickP key)
    (fun acc i => holders.HolderTable.impl.find_loop table key acc i)
    (fun acc i hi => find_loop_step table key acc i hi)
    (fun acc i hi => find_loop_done table key acc i hi) _ none 0#usize (by simp) rfl
  have h0 : (0#usize).val = 0 := rfl
  rw [h0, List.drop_zero] at h
  obtain ⟨e1, e2⟩ := pick_fold uriOf hinj key (rowsOf table.slots) none
  refine ⟨_, h, by rw [e1]; simp [absHolders_eq], fun x hx => ?_⟩
  rcases e2 x hx with hn | hm
  · cases hn
  · exact hm

theorem HolderTable_read_status_spec {H : Std.Usize} (p : Policy) (s : State) (uriOf : Std.U64 → Uri)
    (hinj : Function.Injective uriOf) (table : holders.HolderTable H) (key : Std.U64)
    (hs : s.holders = absHolders uriOf table)
    (hnorm : p.normalizeUri (uriOf key) = uriOf key) :
    ∃ r, holders.HolderTable.impl.read_status table key = ok r ∧
      absRelation r = s.readUri p (uriOf key) := by
  unfold holders.HolderTable.impl.read_status State.readUri
  obtain ⟨found, hfound, hfoundEq, _⟩ := HolderTable_find_spec uriOf hinj table key
  rw [hfound, bind_ok, hs, hnorm, ← hfoundEq]
  cases found with
  | none => exact ⟨.Off, rfl, rfl⟩
  | some h => exact ⟨h.status, rfl, rfl⟩

/-! ## Demand, liveness and coverage -/

theorem peer_any (p : Policy) (uriOf : Std.U64 → Uri) :
    ∀ l : List (Option holders.SubscriberHolder), RowsAgree p uriOf l →
      l.any (slotHits · .Peer) = !((absRows uriOf l).filter (fun h => p.usesPeer h.uri)).isEmpty
  | [], _ => rfl
  | none :: l, hl => by
    rw [List.any_cons, peer_any p uriOf l (fun s hs => hl s (List.mem_cons_of_mem _ hs))]
    simp [slotHits]
  | some h :: l, hl => by
    have hag := hl (some h) List.mem_cons_self h rfl
    rw [List.any_cons, peer_any p uriOf l (fun s hs => hl s (List.mem_cons_of_mem _ hs)), absRows_some,
      List.filter_cons]
    have hu : p.usesPeer (absHolder uriOf h).uri = h.uses_peer := by simp [absHolder, hag.usesPeer]
    rw [hu]
    cases hp : h.uses_peer <;> simp [slotHits, hp]

theorem HolderTable_has_peer_demand_spec {H : Std.Usize} (p : Policy) (s : State) (uriOf : Std.U64 → Uri)
    (table : holders.HolderTable H)
    (hs : s.holders = absHolders uriOf table)
    (hagree : TableAgree p uriOf table) :
    holders.HolderTable.impl.has_peer_demand table = ok (!(s.demand p).isEmpty) := by
  rw [holders.HolderTable.impl.has_peer_demand, any_slot_eq, peer_any p uriOf (rowsOf table.slots) hagree]
  simp [State.demand, hs, absHolders_eq]

theorem alive_any (uriOf : Std.U64 → Uri) (now_ms : Std.U64) :
    ∀ l : List (Option holders.SubscriberHolder),
      l.any (slotHits · (.Alive now_ms)) = !((absRows uriOf l).filter (alive now_ms.val ·.options)).isEmpty
  | [] => rfl
  | none :: l => by rw [List.any_cons, alive_any uriOf now_ms l]; simp [slotHits]
  | some h :: l => by
    rw [List.any_cons, alive_any uriOf now_ms l, absRows_some, List.filter_cons]
    have ha : alive now_ms.val (absHolder uriOf h).options = alive now_ms.val (absOptions h.window) := rfl
    rw [ha]
    cases hA : alive now_ms.val (absOptions h.window) <;> simp [slotHits, hA]

theorem HolderTable_has_alive_holder_spec {H : Std.Usize} (uriOf : Std.U64 → Uri)
    (table : holders.HolderTable H) (now_ms : Std.U64) :
    holders.HolderTable.impl.has_alive_holder table now_ms =
      ok (!((absHolders uriOf table).filter (alive now_ms.val ·.options)).isEmpty) := by
  rw [holders.HolderTable.impl.has_alive_holder, any_slot_eq, alive_any uriOf now_ms, absHolders_eq]

theorem uncovered_any (p : Policy) (uriOf : Std.U64 → Uri) (shared : expiry.ExpiryWindow) :
    ∀ l : List (Option holders.SubscriberHolder), RowsAgree p uriOf l →
      (!l.any (slotHits · (.Uncovered shared))) =
        ((absRows uriOf l).filter (fun h => p.usesPeer h.uri)).all
          fun h => covers (absOptions shared) h.options
  | [], _ => rfl
  | none :: l, hl => by
    rw [List.any_cons, Bool.not_or, uncovered_any p uriOf shared l (fun s hs => hl s (List.mem_cons_of_mem _ hs))]
    simp [slotHits]
  | some h :: l, hl => by
    have hag := hl (some h) List.mem_cons_self h rfl
    rw [List.any_cons, Bool.not_or,
      uncovered_any p uriOf shared l (fun s hs => hl s (List.mem_cons_of_mem _ hs)), absRows_some,
      List.filter_cons]
    have hu : p.usesPeer (absHolder uriOf h).uri = h.uses_peer := by simp [absHolder, hag.usesPeer]
    have hc : covers (absOptions shared) (absHolder uriOf h).options =
        covers (absOptions shared) (absOptions h.window) := rfl
    rw [hu]
    cases hp : h.uses_peer <;> cases hcv : covers (absOptions shared) (absOptions h.window) <;>
      simp [slotHits, hp, hcv, hc]

theorem HolderTable_covers_peer_demand_spec {H : Std.Usize} (p : Policy) (s : State)
    (uriOf : Std.U64 → Uri) (table : holders.HolderTable H) (now_ms : Std.U64)
    (shared : expiry.ExpiryWindow)
    (hs : s.holders = absHolders uriOf table)
    (hagree : TableAgree p uriOf table) :
    holders.HolderTable.impl.covers_peer_demand table now_ms shared =
      ok (alive now_ms.val (absOptions shared) &&
        (s.demand p).all fun h => covers (absOptions shared) h.options) := by
  have hu := uncovered_any p uriOf shared (rowsOf table.slots) hagree
  simp only [holders.HolderTable.impl.covers_peer_demand, ExpiryWindow_is_alive_spec, any_slot_eq,
    bind_ok]
  rw [State.demand, hs, absHolders_eq, ← hu]
  cases (rowsOf table.slots).any (slotHits · (.Uncovered shared)) <;> simp

theorem aggregate_loop_step {H : Std.Usize} (t : holders.HolderTable H)
    (merged merged' : Option expiry.ExpiryWindow) (i : Std.Usize) (hi : i.val < H.val)
    (hf : holders.fold_peer merged ((rowsOf t.slots)[i.val]?.join) = ok merged') :
    holders.HolderTable.impl.aggregate_peer_demand_loop t merged i =
      holders.HolderTable.impl.aggregate_peer_demand_loop t merged'
        (core.num.Usize.saturating_add i 1#usize) := by
  have hi' : i < H := by scalar_tac
  simp only [holders.HolderTable.impl.aggregate_peer_demand_loop,
    holders.HolderTable.impl.aggregate_peer_demand_loop.body]
  simp only [rowsOf, List.getElem?_map] at hf
  conv_lhs => rw [loop.eq_1]
  simp [hi', slot_at_eq, hf, lift]

theorem aggregate_loop_done {H : Std.Usize} (t : holders.HolderTable H)
    (merged : Option expiry.ExpiryWindow) (i : Std.Usize) (hi : ¬ i.val < H.val) :
    holders.HolderTable.impl.aggregate_peer_demand_loop t merged i = ok merged := by
  have hi' : ¬ i < H := by scalar_tac
  simp only [holders.HolderTable.impl.aggregate_peer_demand_loop,
    holders.HolderTable.impl.aggregate_peer_demand_loop.body]
  rw [loop.eq_1]
  simp [hi']

theorem HolderTable_aggregate_peer_demand_spec {H : Std.Usize} (p : Policy) (s : State)
    (uriOf : Std.U64 → Uri) (table : holders.HolderTable H) (policy : relay.TopicPolicy)
    (hs : s.holders = absHolders uriOf table)
    (hagree : TableAgree p uriOf table)
    (hp : PolicyMatches policy p) :
    ∃ w,
      holders.HolderTable.impl.aggregate_peer_demand table policy = ok w ∧
      absOptions w = aggregate p (s.demand p) := by
  unfold holders.HolderTable.impl.aggregate_peer_demand State.demand aggregate
  rw [hs, absHolders_eq]
  set cs := rowsOf table.slots with hcs
  have hlen : cs.length = H.val := rowsOf_length table.slots
  set rows := (absRows uriOf cs).filter (fun h => p.usesPeer h.uri) with hrowsDef
  obtain ⟨o3, hloop, hfold⟩ := loop_inv (H := H)
    (fun acc i => holders.HolderTable.impl.aggregate_peer_demand_loop table acc i)
    (fun i acc => acc.map absOptions =
      foldOptMerge none ((absRows uriOf (cs.take i)).filter (fun h => p.usesPeer h.uri)))
    (fun r => r.map absOptions = foldOptMerge none rows)
    (by
      intro acc i hi hP
      have hi2 : i.val < cs.length := by omega
      have hag : ∀ h, cs[i.val]?.join = some h → HolderAgree p uriOf h := by
        intro h hh
        rw [rows_get_join _ _ hi2] at hh
        exact RowsAgree_get hagree i.val hi2 h hh
      obtain ⟨acc', hacc', hEq⟩ := fold_peer_step p uriOf acc (cs[i.val]?.join) hag
      refine ⟨acc', aggregate_loop_step table acc acc' i hi hacc', ?_⟩
      rw [hEq, hP, take_succ_of_lt cs i.val hi2, absRows_append, List.filter_append,
        rows_get_join _ _ hi2]
      simp [foldOptMerge, List.foldl_append, absRows])
    (by
      intro acc i hi hP
      refine ⟨acc, aggregate_loop_done table acc i hi, ?_⟩
      rw [hP, List.take_of_length_le (l := cs) (show cs.length ≤ i.val by omega)])
    _ none 0#usize (by simp) rfl (by simp [foldOptMerge])
  simp only [hloop, bind_ok]
  have hmatch := foldOptMerge_eq_foldl rows
  rw [← hfold] at hmatch
  cases o3 with
  | none =>
    cases hrows : rows with
    | nil => exact ⟨{ expiry_ms := none, period_ms := none }, rfl, rfl⟩
    | cons hd tl =>
      have : foldOptMerge none (hd :: tl) ≠ none := by
        simp only [foldOptMerge, List.foldl_cons]
        have hgen : ∀ (o : Options) (l : List Holder),
            l.foldl (fun a x => match a with | none => some x.options | some prev => some (mergeOptions prev x)) (some o) ≠ none := by
          intro o l
          induction l generalizing o with
          | nil => simp
          | cons x xs ih => simp [List.foldl_cons, ih]
        exact hgen hd.options tl
      rw [hrows] at hfold
      exact (this hfold.symm).elim
  | some w =>
    cases hrows : rows with
    | nil =>
      rw [hrows] at hfold
      simp [foldOptMerge] at hfold
    | cons hd tl =>
      simp only [hrows, Option.map_some] at hmatch
      rw [hp.indefinite]
      cases hind : p.indefinite with
      | false => exact ⟨w, by simp, by simp [hmatch]⟩
      | true =>
        exact ⟨{ expiry_ms := none, period_ms := w.period_ms }, by simp,
          by simp [absOptions, ← hmatch]⟩


theorem other_any (uriOf : Std.U64 → Uri) (hinj : Function.Injective uriOf) (key : Std.U64) :
    ∀ l : List (Option holders.SubscriberHolder),
      (!l.any (slotHits · (.Other key))) = ((absRows uriOf l).filter (·.uri != uriOf key)).isEmpty
  | [] => rfl
  | none :: l => by rw [List.any_cons, Bool.not_or, other_any uriOf hinj key l]; simp [slotHits]
  | some h :: l => by
    rw [List.any_cons, Bool.not_or, other_any uriOf hinj key l, absRows_some, List.filter_cons]
    by_cases hk : h.caller_key = key
    · simp [slotHits, absHolder, hk]
    · have hne : uriOf h.caller_key ≠ uriOf key := fun he => hk (hinj he)
      simp [slotHits, absHolder, hk, hne]

theorem HolderTable_is_leave_stop_due_spec {H : Std.Usize} (p : Policy) (s : State)
    (uriOf : Std.U64 → Uri) (hinj : Function.Injective uriOf) (table : holders.HolderTable H)
    (policy : relay.TopicPolicy) (key : Std.U64) (direct : holders.DirectRelease)
    (hs : s.holders = absHolders uriOf table)
    (hagree : TableAgree p uriOf table)
    (hp : PolicyMatches policy p)
    (hdirect : (match direct with | .ResidualLease => true | .NotNeeded => false) =
      (s.leases.any (alive s.now ·.options) &&
        !s.calls.any (fun c => c.kind == .stop && c.phase != .superseded))) :
    holders.HolderTable.impl.is_leave_stop_due table policy key direct =
      ok (leaveDue p s (uriOf key)) := by
  obtain ⟨found, hfound, hfoundEq, hmem⟩ := HolderTable_find_spec uriOf hinj table key
  unfold holders.HolderTable.impl.is_leave_stop_due leaveDue
  rw [any_slot_eq]
  simp only [bind_ok, hfound]
  have hlastEq : (!((rowsOf table.slots).any (slotHits · (.Other key)))) =
      ((absHolders uriOf table).filter (·.uri != uriOf key)).isEmpty := by
    rw [absHolders_eq, ← other_any uriOf hinj key]
  have hrem :
      (if (rowsOf table.slots).any (slotHits · (.Other key)) = true then
        ok holders.RemainingHolders.HasOther
       else ok holders.RemainingHolders.Last : Result holders.RemainingHolders) =
      ok (if ((absHolders uriOf table).filter (·.uri != uriOf key)).isEmpty then
        holders.RemainingHolders.Last else holders.RemainingHolders.HasOther) := by
    rw [← hlastEq]
    cases (rowsOf table.slots).any (slotHits · (.Other key)) <;> rfl
  rw [hrem]
  simp only [bind_ok]
  rw [hs, ← hfoundEq]
  generalize ((absHolders uriOf table).filter (·.uri != uriOf key)).isEmpty = last
  cases found with
  | none =>
    cases last <;> simp [holders.is_slot_stop_due]
  | some h =>
    have hmemh := hmem h rfl
    have hag := hagree (some h) hmemh h rfl
    simp only [holders.is_slot_stop_due, Option.map_some, absHolder, stopDue]
    rw [← hag.usesPeer, ← hp.remote, ← hp.version]
    cases h.uses_peer with
    | true =>
      cases last <;> cases h.status <;> cases policy.version <;> cases policy.remote <;>
        simp [absRelation, absVersion]
    | false =>
      rw [Bool.and_assoc, Bool.and_assoc, ← hdirect]
      cases last <;> cases policy.version <;> cases policy.remote <;> cases direct <;>
        simp [absVersion]

/-! ## Rewriting every cell (`edit_slots`) -/

/-- The pure rewrite `edit_slot` applies to one cell. -/
def editP (e : holders.SlotEdit) (o : Option holders.SubscriberHolder) : Option holders.SubscriberHolder :=
  match e with
  | .Drop k => o.filter (·.caller_key != k)
  | .KeepAlive t => o.filter fun h => alive t.val (absOptions h.window)
  | .SetPeer r => o.map fun h => if h.uses_peer then { h with status := r } else h

theorem edit_slot_eq (o : Option holders.SubscriberHolder) (e : holders.SlotEdit) :
    holders.edit_slot o e = ok (editP e o) := by
  cases e with
  | Drop k =>
    cases o with
    | none => rfl
    | some h =>
      by_cases hk : h.caller_key = k
      · simp [holders.edit_slot, holders.drop_key, editP, hk, Option.filter]
      · simp [holders.edit_slot, holders.drop_key, editP, hk, Option.filter]
  | KeepAlive t =>
    cases o with
    | none => rfl
    | some h =>
      simp only [holders.edit_slot, holders.keep_alive, editP, ExpiryWindow_is_alive_spec, bind_ok]
      cases ha : alive t.val (absOptions h.window) <;> simp [Option.filter, ha]
  | SetPeer r =>
    cases o with
    | none => rfl
    | some h =>
      cases hp : h.uses_peer <;> simp [holders.edit_slot, holders.map_peer, editP, hp]

theorem edit_loop_step {H : Std.Usize} (e : holders.SlotEdit) (slots slots' : Array holders.HolderSlot H)
    (i : Std.Usize) (hi : i.val < H.val)
    (hput : holders.put_slot slots i (editP e ((rowsOf slots)[i.val]?.join)) = ok slots') :
    holders.edit_slots_loop slots e i = holders.edit_slots_loop slots' e (core.num.Usize.saturating_add i 1#usize) := by
  have hi' : i < H := by scalar_tac
  simp only [holders.edit_slots_loop, holders.edit_slots_loop.body]
  simp only [rowsOf, List.getElem?_map] at hput
  conv_lhs => rw [loop.eq_1]
  simp [hi', slot_at_eq, edit_slot_eq, hput, lift]

theorem edit_loop_done {H : Std.Usize} (e : holders.SlotEdit) (slots : Array holders.HolderSlot H)
    (i : Std.Usize) (hi : ¬ i.val < H.val) :
    holders.edit_slots_loop slots e i = ok slots := by
  have hi' : ¬ i < H := by scalar_tac
  simp only [holders.edit_slots_loop, holders.edit_slots_loop.body]
  rw [loop.eq_1]
  simp [hi']

theorem map_prefix_get {α : Type} (f : α → α) (l : List α) (i : Nat) (h : i < l.length) :
    ((l.take i).map f ++ l.drop i)[i]? = some l[i] := by
  have hlen : ((l.take i).map f).length = i := by simp; omega
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.drop_eq_getElem_cons h]
  rfl

theorem map_prefix_set {α : Type} (f : α → α) (l : List α) (i : Nat) (h : i < l.length) :
    ((l.take i).map f ++ l.drop i).set i (f l[i]) = (l.take (i + 1)).map f ++ l.drop (i + 1) := by
  have hlen : ((l.take i).map f).length = i := by simp; omega
  rw [List.drop_eq_getElem_cons h, take_succ_of_lt l i h, List.map_append, List.append_assoc]
  rw [List.set_append_right _ _ (by omega), hlen, Nat.sub_self]
  rfl

/-- `edit_slots` applies `editP e` to every cell, for every capacity. -/
theorem edit_slots_eq {H : Std.Usize} (slots : Array holders.HolderSlot H) (e : holders.SlotEdit) :
    ∃ r, holders.edit_slots slots e = ok r ∧ rowsOf r = (rowsOf slots).map (editP e) := by
  set cs := rowsOf slots
  have hlen : cs.length = H.val := rowsOf_length slots
  obtain ⟨r, hr, hq⟩ := loop_inv (H := H) (fun a i => holders.edit_slots_loop a e i)
    (fun i a => rowsOf a = (cs.take i).map (editP e) ++ cs.drop i)
    (fun r => rowsOf r = cs.map (editP e))
    (by
      intro a i hi hP
      have hi2 : i.val < cs.length := by omega
      have hget : (rowsOf a)[i.val]?.join = cs[i.val] := by
        rw [hP, map_prefix_get _ _ _ hi2]; rfl
      obtain ⟨a', ha', hv⟩ := put_slot_spec a i (editP e ((rowsOf a)[i.val]?.join))
      refine ⟨a', edit_loop_step e a a' i hi ha', ?_⟩
      change a'.val.map (·.holder) = _
      rw [hv]
      change (rowsOf a).set i.val _ = _
      rw [hget, hP, map_prefix_set _ _ _ hi2])
    (by
      intro a i hi hP
      refine ⟨a, edit_loop_done e a i hi, ?_⟩
      rw [hP, List.take_of_length_le (l := cs) (show cs.length ≤ i.val by omega),
        List.drop_eq_nil_of_le (show cs.length ≤ i.val by omega), List.append_nil])
    _ slots 0#usize (by simp) rfl
    (by change rowsOf slots = (cs.take 0).map (editP e) ++ cs.drop 0; simp [cs])
  exact ⟨r, hr, hq⟩

theorem editP_agree (p : Policy) (uriOf : Std.U64 → Uri) (e : holders.SlotEdit) :
    ∀ l : List (Option holders.SubscriberHolder), RowsAgree p uriOf l → RowsAgree p uriOf (l.map (editP e)) := by
  intro l hl s hs h hh
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hs
  cases o with
  | none => cases e <;> simp [editP] at hh
  | some x =>
    have hag := hl (some x) ho x rfl
    cases e with
    | Drop k =>
      simp only [editP, Option.filter_some] at hh
      split_ifs at hh; cases hh; exact hag
    | KeepAlive t =>
      simp only [editP, Option.filter_some] at hh
      split_ifs at hh; cases hh; exact hag
    | SetPeer r =>
      simp only [editP, Option.map_some] at hh
      cases hh
      split_ifs
      · exact ⟨hag.usesPeer, hag.forwarding⟩
      · exact hag

theorem absRows_drop (uriOf : Std.U64 → Uri) (hinj : Function.Injective uriOf) (key : Std.U64) :
    ∀ l : List (Option holders.SubscriberHolder),
      absRows uriOf (l.map (editP (.Drop key))) = (absRows uriOf l).filter (·.uri != uriOf key)
  | [] => rfl
  | none :: l => by simpa [editP] using absRows_drop uriOf hinj key l
  | some h :: l => by
    have ih := absRows_drop uriOf hinj key l
    by_cases hk : h.caller_key = key
    · simp [editP, Option.filter_some, hk, absHolder, ih]
    · have hne : uriOf h.caller_key ≠ uriOf key := fun he => hk (hinj he)
      simp [editP, Option.filter_some, hk, absHolder, hne, ih]

theorem absRows_keep (uriOf : Std.U64 → Uri) (t : Std.U64) :
    ∀ l : List (Option holders.SubscriberHolder),
      absRows uriOf (l.map (editP (.KeepAlive t))) = (absRows uriOf l).filter (alive t.val ·.options)
  | [] => rfl
  | none :: l => by simpa [editP] using absRows_keep uriOf t l
  | some h :: l => by
    have ih := absRows_keep uriOf t l
    cases ha : alive t.val (absOptions h.window) <;>
      simp [editP, Option.filter_some, ha, absHolder, ih]

theorem absRows_setPeer (p : Policy) (uriOf : Std.U64 → Uri) (r : relay.TopicRelation) :
    ∀ l : List (Option holders.SubscriberHolder), RowsAgree p uriOf l →
      absRows uriOf (l.map (editP (.SetPeer r))) =
        (absRows uriOf l).map
          (fun h => { h with status := if p.usesPeer h.uri then absRelation r else h.status })
  | [], _ => rfl
  | none :: l, hl => by
    simpa [editP] using absRows_setPeer p uriOf r l (fun s hs => hl s (List.mem_cons_of_mem _ hs))
  | some h :: l, hl => by
    have ih := absRows_setPeer p uriOf r l (fun s hs => hl s (List.mem_cons_of_mem _ hs))
    have hag := hl (some h) List.mem_cons_self h rfl
    cases hp : h.uses_peer
    · have hp' : p.usesPeer (uriOf h.caller_key) = false := by rw [← hag.usesPeer, hp]
      simp [editP, hp, absHolder, hp', ih]
    · have hp' : p.usesPeer (uriOf h.caller_key) = true := by rw [← hag.usesPeer, hp]
      simp [editP, hp, absHolder, hp', ih]

theorem HolderTable_remove_spec {H : Std.Usize} (p : Policy) (uriOf : Std.U64 → Uri)
    (hinj : Function.Injective uriOf) (table : holders.HolderTable H) (key : Std.U64)
    (hagree : TableAgree p uriOf table) :
    ∃ removed t',
      holders.HolderTable.impl.remove table key = ok (removed, t') ∧
      absHolders uriOf t' = (absHolders uriOf table).filter (·.uri != uriOf key) ∧
      removed.map (absHolder uriOf) = (absHolders uriOf table).find? (·.uri == uriOf key) ∧
      TableAgree p uriOf t' := by
  obtain ⟨found, hfound, hfoundEq, _⟩ := HolderTable_find_spec uriOf hinj table key
  obtain ⟨a, ha, hrows⟩ := edit_slots_eq table.slots (.Drop key)
  refine ⟨found, { slots := a }, by simp [holders.HolderTable.impl.remove, hfound, ha], ?_, hfoundEq, ?_⟩
  · rw [absHolders_eq, absHolders_eq]; exact (congrArg (absRows uriOf) hrows).trans (absRows_drop uriOf hinj key _)
  · show RowsAgree p uriOf (rowsOf a)
    rw [hrows]; exact editP_agree p uriOf _ _ hagree

theorem HolderTable_expire_spec {H : Std.Usize} (uriOf : Std.U64 → Uri) (table : holders.HolderTable H)
    (now_ms : Std.U64) :
    ∃ t',
      holders.HolderTable.impl.expire table now_ms = ok t' ∧
      absHolders uriOf t' = (absHolders uriOf table).filter (alive now_ms.val ·.options) ∧
      (∀ p, TableAgree p uriOf table → TableAgree p uriOf t') := by
  obtain ⟨a, ha, hrows⟩ := edit_slots_eq table.slots (.KeepAlive now_ms)
  refine ⟨{ slots := a }, by simp [holders.HolderTable.impl.expire, ha], ?_, ?_⟩
  · rw [absHolders_eq, absHolders_eq]; exact (congrArg (absRows uriOf) hrows).trans (absRows_keep uriOf now_ms _)
  · intro p hagree
    show RowsAgree p uriOf (rowsOf a)
    rw [hrows]; exact editP_agree p uriOf _ _ hagree

theorem HolderTable_set_peer_status_spec {H : Std.Usize} (p : Policy) (uriOf : Std.U64 → Uri)
    (table : holders.HolderTable H) (r : relay.TopicRelation)
    (hagree : TableAgree p uriOf table) :
    ∃ t',
      holders.HolderTable.impl.set_peer_status table r = ok t' ∧
      absHolders uriOf t' =
        (absHolders uriOf table).map
          (fun h => { h with status := if p.usesPeer h.uri then absRelation r else h.status }) ∧
      TableAgree p uriOf t' := by
  obtain ⟨a, ha, hrows⟩ := edit_slots_eq table.slots (.SetPeer r)
  refine ⟨{ slots := a }, by simp [holders.HolderTable.impl.set_peer_status, ha], ?_, ?_⟩
  · rw [absHolders_eq, absHolders_eq]
    exact (congrArg (absRows uriOf) hrows).trans (absRows_setPeer p uriOf r _ hagree)
  · show RowsAgree p uriOf (rowsOf a)
    rw [hrows]; exact editP_agree p uriOf _ _ hagree

/-- `row i` returns the row in cell `i` (`none` past the end). -/
theorem HolderTable_row_spec {H : Std.Usize} (table : holders.HolderTable H) (index : Std.Usize) :
    holders.HolderTable.impl.row table index = ok ((cells table)[index.val]?.join) := by
  rw [holders.HolderTable.impl.row, slot_at_eq]; rfl

/-! ## Joining (`upsert`) -/

theorem drop_key_eq (o : Option holders.SubscriberHolder) (key : Std.U64) :
    holders.drop_key o key = ok (editP (.Drop key) o) := by
  have h := edit_slot_eq o (.Drop key)
  simpa [holders.edit_slot] using h

theorem absRows_eq_map (uriOf : Std.U64 → Uri) :
    ∀ l : List (Option holders.SubscriberHolder), absRows uriOf l = (l.filterMap id).map (absHolder uriOf)
  | [] => rfl
  | none :: l => by simpa using absRows_eq_map uriOf l
  | some h :: l => by simpa using absRows_eq_map uriOf l

theorem absRows_some_map (uriOf : Std.U64 → Uri) (l : List holders.SubscriberHolder) :
    absRows uriOf (l.map some) = l.map (absHolder uriOf) := by
  rw [absRows_eq_map]; simp

theorem absRows_replicate_none (uriOf : Std.U64 → Uri) (n : Nat) :
    absRows uriOf (List.replicate n none) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

/-- The rows kept from the first `i` cells: every other caller's row, in order. -/
def keptRows (key : Std.U64) (cs : List (Option holders.SubscriberHolder)) (i : Nat) :
    List holders.SubscriberHolder :=
  ((cs.take i).map (editP (.Drop key))).filterMap id

theorem keptRows_succ (key : Std.U64) (cs : List (Option holders.SubscriberHolder)) (i : Nat)
    (h : i < cs.length) :
    keptRows key cs (i + 1) = keptRows key cs i ++ (editP (.Drop key) cs[i]).toList := by
  unfold keptRows
  rw [take_succ_of_lt cs i h, List.map_append, List.filterMap_append]
  cases hc : editP (.Drop key) cs[i] <;> simp [hc]

/-- The loop's cells while it has not refused: `incoming`, then the kept rows, then empties. -/
def joinedRows (incoming : holders.SubscriberHolder) (ks : List holders.SubscriberHolder) (n : Nat) :
    List (Option holders.SubscriberHolder) :=
  some incoming :: ks.map some ++ List.replicate (n - (ks.length + 1)) none

theorem joinedRows_set (incoming h : holders.SubscriberHolder) (ks : List holders.SubscriberHolder)
    (n : Nat) (hn : ks.length + 1 < n) :
    (joinedRows incoming ks n).set (ks.length + 1) (some h) = joinedRows incoming (ks ++ [h]) n := by
  unfold joinedRows
  have hk : n - (ks.length + 1) = (n - (ks.length + 1 + 1)) + 1 := by omega
  rw [hk, List.replicate_succ, List.cons_append, List.set_cons_succ,
    List.set_append_right _ _ (by simp)]
  simp [List.length_append, List.length_map]

theorem upsert_loop_some_lt {H : Std.Usize} (t : holders.HolderTable H) (key : Std.U64)
    (rows rows' : Array holders.HolderSlot H) (full : Bool) (next i : Std.Usize) (h : holders.SubscriberHolder)
    (hi : i.val < H.val) (hk : editP (.Drop key) ((rowsOf t.slots)[i.val]?.join) = some h)
    (hn : next.val < H.val) (hput : holders.put_slot rows next (some h) = ok rows') :
    holders.HolderTable.impl.upsert_loop t key rows full next i =
      holders.HolderTable.impl.upsert_loop t key rows' full (core.num.Usize.saturating_add next 1#usize)
        (core.num.Usize.saturating_add i 1#usize) := by
  have hi' : i < H := by scalar_tac
  have hn' : next < H := by scalar_tac
  simp only [rowsOf, List.getElem?_map] at hk
  simp only [holders.HolderTable.impl.upsert_loop, holders.HolderTable.impl.upsert_loop.body]
  conv_lhs => rw [loop.eq_1]
  simp [hi', hn', slot_at_eq, drop_key_eq, hk, hput, lift, core.option.Option.is_some]

theorem upsert_loop_some_ge {H : Std.Usize} (t : holders.HolderTable H) (key : Std.U64)
    (rows : Array holders.HolderSlot H) (full : Bool) (next i : Std.Usize) (h : holders.SubscriberHolder)
    (hi : i.val < H.val) (hk : editP (.Drop key) ((rowsOf t.slots)[i.val]?.join) = some h)
    (hn : ¬ next.val < H.val) :
    holders.HolderTable.impl.upsert_loop t key rows full next i =
      holders.HolderTable.impl.upsert_loop t key rows true next (core.num.Usize.saturating_add i 1#usize) := by
  have hi' : i < H := by scalar_tac
  have hn' : ¬ next < H := by scalar_tac
  simp only [rowsOf, List.getElem?_map] at hk
  simp only [holders.HolderTable.impl.upsert_loop, holders.HolderTable.impl.upsert_loop.body]
  conv_lhs => rw [loop.eq_1]
  simp [hi', hn', slot_at_eq, drop_key_eq, hk, lift, core.option.Option.is_some]

theorem upsert_loop_none {H : Std.Usize} (t : holders.HolderTable H) (key : Std.U64)
    (rows : Array holders.HolderSlot H) (full : Bool) (next i : Std.Usize)
    (hi : i.val < H.val) (hk : editP (.Drop key) ((rowsOf t.slots)[i.val]?.join) = none) :
    holders.HolderTable.impl.upsert_loop t key rows full next i =
      holders.HolderTable.impl.upsert_loop t key rows full next (core.num.Usize.saturating_add i 1#usize) := by
  have hi' : i < H := by scalar_tac
  simp only [rowsOf, List.getElem?_map] at hk
  simp only [holders.HolderTable.impl.upsert_loop, holders.HolderTable.impl.upsert_loop.body]
  conv_lhs => rw [loop.eq_1]
  simp [hi', slot_at_eq, drop_key_eq, hk, lift, core.option.Option.is_some]

theorem upsert_loop_done {H : Std.Usize} (t : holders.HolderTable H) (key : Std.U64)
    (rows : Array holders.HolderSlot H) (full : Bool) (next i : Std.Usize) (hi : ¬ i.val < H.val) :
    holders.HolderTable.impl.upsert_loop t key rows full next i = ok (t, rows, full) := by
  have hi' : ¬ i < H := by scalar_tac
  simp only [holders.HolderTable.impl.upsert_loop, holders.HolderTable.impl.upsert_loop.body]
  rw [loop.eq_1]
  simp [hi']

/-- The `upsert` loop invariant after `i` cells. -/
def UpsertInv {H : Std.Usize} (incoming : holders.SubscriberHolder) (key : Std.U64)
    (cs : List (Option holders.SubscriberHolder)) (i : Nat)
    (st : Array holders.HolderSlot H × Bool × Std.Usize) : Prop :=
  (st.2.1 = true ↔ (H.val = 0 ∨ H.val ≤ (keptRows key cs i).length)) ∧
  (st.2.1 = false → st.2.2.val = (keptRows key cs i).length + 1 ∧
    rowsOf st.1 = joinedRows incoming (keptRows key cs i) H.val)

/-- `upsert` puts `incoming` first over every other row (the join rows of spec `acceptJoin`).
It refuses, unchanged, exactly when the other callers' rows already fill all `H` cells. -/
theorem HolderTable_upsert_spec {H : Std.Usize} (p : Policy) (uriOf : Std.U64 → Uri)
    (hinj : Function.Injective uriOf) (table : holders.HolderTable H)
    (incoming : holders.SubscriberHolder) (hagree : TableAgree p uriOf table)
    (hin : HolderAgree p uriOf incoming) :
    let others := (absHolders uriOf table).filter (·.uri != uriOf incoming.caller_key)
    ∃ res t',
      holders.HolderTable.impl.upsert table incoming = ok (res, t') ∧
      TableAgree p uriOf t' ∧
      match res with
      | .Ok () => others.length < H.val ∧ absHolders uriOf t' = absHolder uriOf incoming :: others
      | .Err () => H.val ≤ others.length ∧ t' = table := by
  intro others
  set key := incoming.caller_key with hkey
  set cs := rowsOf table.slots with hcs
  have hlen : cs.length = H.val := rowsOf_length table.slots
  have hothers : others = (keptRows key cs H.val).map (absHolder uriOf) := by
    simp only [others]
    rw [absHolders_eq, ← hkey, ← hcs, ← absRows_drop uriOf hinj key cs, absRows_eq_map, keptRows,
      List.take_of_length_le (by omega)]
  obtain ⟨rows1, hrows1, hrows1v⟩ := put_slot_spec (Array.repeat H holders.EMPTY_SLOT) 0#usize (some incoming)
  have hinit : UpsertInv incoming key cs 0 (rows1, decide (H = 0#usize), 1#usize) := by
    have hk0 : keptRows key cs 0 = [] := by simp [keptRows]
    refine ⟨?_, ?_⟩
    · simp only [hk0, List.length_nil, Nat.le_zero, or_self, decide_eq_true_eq]
      constructor
      · intro h; subst h; rfl
      · intro h; scalar_tac
    · intro hf
      have hH : H.val ≠ 0 := by intro h0; simp at hf; apply hf; scalar_tac
      refine ⟨by simp [hk0], ?_⟩
      change rows1.val.map (·.holder) = _
      rw [hrows1v, hk0]
      obtain ⟨m, hm⟩ : ∃ m, H.val = m + 1 := ⟨H.val - 1, by omega⟩
      simp [joinedRows, holders.EMPTY_SLOT, hm, List.replicate_succ]
  obtain ⟨⟨t1, rows2, full⟩, hloop, hQ⟩ := loop_inv (H := H)
    (fun st i => holders.HolderTable.impl.upsert_loop table key st.1 st.2.1 st.2.2 i)
    (fun i st => UpsertInv incoming key cs i st)
    (fun r => r.1 = table ∧
      (r.2.2 = true ↔ (H.val = 0 ∨ H.val ≤ (keptRows key cs H.val).length)) ∧
      (r.2.2 = false → rowsOf r.2.1 = joinedRows incoming (keptRows key cs H.val) H.val))
    (by
      rintro ⟨rows, full, next⟩ i hi hP
      simp only [UpsertInv] at hP ⊢
      obtain ⟨hfull, hrest⟩ := hP
      have hi2 : i.val < cs.length := by omega
      have hks := keptRows_succ key cs i.val hi2
      have hget : (rowsOf table.slots)[i.val]?.join = cs[i.val] := rows_get_join _ _ hi2
      cases hkp : editP (.Drop key) cs[i.val] with
      | none =>
        rw [hkp, Option.toList_none, List.append_nil] at hks
        refine ⟨(rows, full, next), upsert_loop_none table key rows full next i hi (by rw [hget, hkp]), ?_⟩
        simp only [hks]
        exact ⟨hfull, hrest⟩
      | some h =>
        rw [hkp, Option.toList_some] at hks
        have hlen1 : (keptRows key cs (i.val + 1)).length = (keptRows key cs i.val).length + 1 := by
          rw [hks]; simp
        by_cases hn : next.val < H.val
        · obtain ⟨rows', hput, hv⟩ := put_slot_spec rows next (some h)
          refine ⟨(rows', full, core.num.Usize.saturating_add next 1#usize),
            upsert_loop_some_lt table key rows rows' full next i h hi (by rw [hget, hkp]) hn hput, ?_⟩
          have hs := saturating_succ hn
          cases hf : full with
          | true =>
            simp only [hf, true_iff] at hfull
            refine ⟨?_, fun h => by simp at h⟩
            simp only [true_iff, hlen1]; omega
          | false =>
            simp only [hf, Bool.false_eq_true, false_iff, not_or] at hfull
            obtain ⟨hnext, hrowsv⟩ := hrest hf
            have hlt : (keptRows key cs i.val).length + 1 < H.val := by omega
            refine ⟨?_, ?_⟩
            · simp only [Bool.false_eq_true, false_iff, not_or, hlen1]; omega
            · intro _
              refine ⟨by rw [hs, hnext, hlen1], ?_⟩
              change rows'.val.map (·.holder) = _
              rw [hv]
              change (rowsOf rows).set next.val (some h) = _
              rw [hrowsv, hnext, hks, joinedRows_set _ _ _ _ hlt]
        · refine ⟨(rows, true, next),
            upsert_loop_some_ge table key rows full next i h hi (by rw [hget, hkp]) hn, ?_⟩
          refine ⟨?_, fun h => by simp at h⟩
          simp only [true_iff, hlen1]
          cases hf : full with
          | true =>
            simp only [hf, true_iff] at hfull
            omega
          | false =>
            obtain ⟨hnext, _⟩ := hrest hf
            omega)
    (by
      rintro ⟨rows, full, next⟩ i hi hP
      simp only [UpsertInv] at hP
      have hk : keptRows key cs i.val = keptRows key cs H.val := by
        unfold keptRows
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [hk] at hP
      exact ⟨(table, rows, full), upsert_loop_done table key rows full next i hi, rfl, hP.1,
        fun hf => (hP.2 hf).2⟩)
    _ (rows1, decide (H = 0#usize), 1#usize) 0#usize (by simp) rfl hinit
  obtain ⟨ht1, hfullIff, hrest⟩ := hQ
  simp only at ht1 hfullIff hrest
  rw [ht1] at hloop
  have hup : holders.HolderTable.impl.upsert table incoming =
      (if full then ok (core.result.Result.Err (), table)
       else ok (core.result.Result.Ok (), { slots := rows2 })) := by
    simp only [holders.HolderTable.impl.upsert, hrows1, bind_ok]
    rw [hloop]
    simp
  cases hf : full with
  | true =>
    refine ⟨.Err (), table, by rw [hup, hf]; rfl, hagree, ?_⟩
    simp only [hf, true_iff] at hfullIff
    refine ⟨?_, rfl⟩
    rw [hothers, List.length_map]
    omega
  | false =>
    simp only [hf, Bool.false_eq_true, false_iff, not_or] at hfullIff
    have hrowsv := hrest hf
    refine ⟨.Ok (), { slots := rows2 }, by rw [hup, hf]; rfl, ?_, ?_⟩
    · intro s hs x hx
      have hs' : s ∈ joinedRows incoming (keptRows key cs H.val) H.val := by
        rw [← hrowsv]; exact hs
      simp only [joinedRows, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_replicate] at hs'
      rcases hs' with hs1 | ⟨y, hy, hys⟩ | ⟨_, hs3⟩
      · rw [hs1] at hx; cases hx; exact hin
      · rw [← hys] at hx
        have hyx : y = x := Option.some.inj hx
        subst hyx
        simp only [keptRows, List.mem_filterMap, List.mem_map, id] at hy
        obtain ⟨o, ⟨c, hc, hco⟩, hoy⟩ := hy
        subst hoy
        have hcmem : c ∈ cs := List.mem_of_mem_take hc
        cases c with
        | none => simp [editP] at hco
        | some z =>
          have hz : z = y := by
            simp only [editP, Option.filter_some] at hco
            split_ifs at hco; cases hco; rfl
          subst hz
          exact hagree (some z) hcmem z rfl
      · rw [hs3] at hx; cases hx
    · refine ⟨by rw [hothers, List.length_map]; omega, ?_⟩
      rw [absHolders_eq, show rowsOf ({ slots := rows2 } : holders.HolderTable H).slots = rowsOf rows2 from rfl,
        hrowsv, hothers]
      simp [joinedRows, absRows_append, absRows_some_map, absRows_replicate_none]

end UpSubscriptionCore
