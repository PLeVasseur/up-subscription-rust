-- SPDX-License-Identifier: Apache-2.0
import UpSubscriptionCore.State

/-!
# Value semantics: `PartialEq` and derived `Clone`

Every extracted `PartialEq::eq` on a value type is propositional equality (`decide (a = b)`).
`HolderTable` compares the occupied rows in order, ignoring empty cells left by removals
(`tableRows a = tableRows b`), and `StateParts`, `StatePartsError`, and `SubscriptionState`
inherit that logical equality through `partsView`. Every extracted `Clone` of a `Copy` type
(including private table-storage helpers `HolderSlot`, `SlotTest`, and `SlotEdit`) is the identity.
-/

open Aeneas Aeneas.Std Result

namespace UpSubscriptionCore

/-! ## `Clone` -/

theorem ExpiryWindow_clone (x : expiry.ExpiryWindow) :
    expiry.ExpiryWindow.Insts.CoreCloneClone.clone x = ok x := rfl

theorem StopDebt_clone (x : expiry.StopDebt) :
    expiry.StopDebt.Insts.CoreCloneClone.clone x = ok x := rfl

theorem SubscriberHolder_clone (x : holders.SubscriberHolder) :
    holders.SubscriberHolder.Insts.CoreCloneClone.clone x = ok x := rfl

theorem TableFull_clone (x : holders.TableFull) :
    holders.TableFull.Insts.CoreCloneClone.clone x = ok x := rfl

theorem HolderSlot_clone (x : holders.HolderSlot) :
    holders.HolderSlot.Insts.CoreCloneClone.clone x = ok x := rfl

theorem SlotTest_clone (x : holders.SlotTest) :
    holders.SlotTest.Insts.CoreCloneClone.clone x = ok x := rfl

theorem SlotEdit_clone (x : holders.SlotEdit) :
    holders.SlotEdit.Insts.CoreCloneClone.clone x = ok x := rfl

theorem RelayVersion_clone (x : relay.RelayVersion) :
    relay.RelayVersion.Insts.CoreCloneClone.clone x = ok x := rfl

theorem TopicRelation_clone (x : relay.TopicRelation) :
    relay.TopicRelation.Insts.CoreCloneClone.clone x = ok x := rfl

theorem RelayKind_clone (x : relay.RelayKind) :
    relay.RelayKind.Insts.CoreCloneClone.clone x = ok x := rfl

theorem AuthorityClass_clone (x : relay.AuthorityClass) :
    relay.AuthorityClass.Insts.CoreCloneClone.clone x = ok x := rfl

theorem TopicAddress_clone (x : relay.TopicAddress) :
    relay.TopicAddress.Insts.CoreCloneClone.clone x = ok x := rfl

theorem TopicCheckRequest_clone (x : relay.TopicCheckRequest) :
    relay.TopicCheckRequest.Insts.CoreCloneClone.clone x = ok x := rfl

theorem TopicPolicy_clone (x : relay.TopicPolicy) :
    relay.TopicPolicy.Insts.CoreCloneClone.clone x = ok x := rfl

theorem RelayRequest_clone (x : relay.RelayRequest) :
    relay.RelayRequest.Insts.CoreCloneClone.clone x = ok x := rfl

theorem TopicError_clone (x : relay.TopicError) :
    relay.TopicError.Insts.CoreCloneClone.clone x = ok x := rfl

theorem RelayError_clone (x : relay.RelayError) :
    relay.RelayError.Insts.CoreCloneClone.clone x = ok x := rfl

theorem StatusCodeError_clone (x : relay.StatusCodeError) :
    relay.StatusCodeError.Insts.CoreCloneClone.clone x = ok x := rfl

theorem AttemptPhase_clone (x : state.AttemptPhase) :
    state.AttemptPhase.Insts.CoreCloneClone.clone x = ok x := rfl

theorem AttemptTiming_clone (x : state.AttemptTiming) :
    state.AttemptTiming.Insts.CoreCloneClone.clone x = ok x := rfl

theorem StateRefusal_clone (x : state.StateRefusal) :
    state.StateRefusal.Insts.CoreCloneClone.clone x = ok x := rfl

theorem ResetCaller_clone (x : state.ResetCaller) :
    state.ResetCaller.Insts.CoreCloneClone.clone x = ok x := rfl

theorem ResetError_clone (x : state.ResetError) :
    state.ResetError.Insts.CoreCloneClone.clone x = ok x := rfl

/-! ## `PartialEq` on value types -/

theorem RelayVersion_eq (a b : relay.RelayVersion) :
    relay.RelayVersion.Insts.CoreCmpPartialEqRelayVersion.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [relay.RelayVersion.Insts.CoreCmpPartialEqRelayVersion.eq,
    relay.RelayVersion.read_discriminant]

theorem TopicRelation_eq (a b : relay.TopicRelation) :
    relay.TopicRelation.Insts.CoreCmpPartialEqTopicRelation.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [relay.TopicRelation.Insts.CoreCmpPartialEqTopicRelation.eq,
    relay.TopicRelation.read_discriminant]

theorem RelayKind_eq (a b : relay.RelayKind) :
    relay.RelayKind.Insts.CoreCmpPartialEqRelayKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [relay.RelayKind.Insts.CoreCmpPartialEqRelayKind.eq,
    relay.RelayKind.read_discriminant]

theorem AuthorityClass_eq (a b : relay.AuthorityClass) :
    relay.AuthorityClass.Insts.CoreCmpPartialEqAuthorityClass.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [relay.AuthorityClass.Insts.CoreCmpPartialEqAuthorityClass.eq,
    relay.AuthorityClass.read_discriminant]

theorem TopicError_eq (a b : relay.TopicError) :
    relay.TopicError.Insts.CoreCmpPartialEqTopicError.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [relay.TopicError.Insts.CoreCmpPartialEqTopicError.eq,
    relay.TopicError.read_discriminant]

theorem RelayError_eq (a b : relay.RelayError) :
    relay.RelayError.Insts.CoreCmpPartialEqRelayError.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [relay.RelayError.Insts.CoreCmpPartialEqRelayError.eq,
    relay.RelayError.read_discriminant, TopicError_eq]

theorem StatusCodeError_eq (a b : relay.StatusCodeError) :
    relay.StatusCodeError.Insts.CoreCmpPartialEqStatusCodeError.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [relay.StatusCodeError.Insts.CoreCmpPartialEqStatusCodeError.eq,
    relay.StatusCodeError.read_discriminant]

theorem AttemptPhase_eq (a b : state.AttemptPhase) :
    state.AttemptPhase.Insts.CoreCmpPartialEqAttemptPhase.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [state.AttemptPhase.Insts.CoreCmpPartialEqAttemptPhase.eq,
    state.AttemptPhase.read_discriminant]

theorem StateRefusal_eq (a b : state.StateRefusal) :
    state.StateRefusal.Insts.CoreCmpPartialEqStateRefusal.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [state.StateRefusal.Insts.CoreCmpPartialEqStateRefusal.eq,
    state.StateRefusal.read_discriminant]

theorem ResetCaller_eq (a b : state.ResetCaller) :
    state.ResetCaller.Insts.CoreCmpPartialEqResetCaller.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [state.ResetCaller.Insts.CoreCmpPartialEqResetCaller.eq,
    state.ResetCaller.read_discriminant]

theorem ResetError_eq (a b : state.ResetError) :
    state.ResetError.Insts.CoreCmpPartialEqResetError.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [state.ResetError.Insts.CoreCmpPartialEqResetError.eq,
    state.ResetError.read_discriminant]

theorem TableFull_eq (a b : holders.TableFull) :
    holders.TableFull.Insts.CoreCmpPartialEqTableFull.eq a b = ok (decide (a = b)) := by
  cases a; cases b; rfl

theorem same_instant_spec (a b : Option Std.U64) :
    expiry.same_instant a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [expiry.same_instant]

theorem same_period_spec (a b : Option Std.U32) :
    expiry.same_period a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [expiry.same_period]

theorem ExpiryWindow_eq (a b : expiry.ExpiryWindow) :
    expiry.ExpiryWindow.Insts.CoreCmpPartialEqExpiryWindow.eq a b = ok (decide (a = b)) := by
  obtain ⟨ae, ap⟩ := a
  obtain ⟨be, bp⟩ := b
  simp only [expiry.ExpiryWindow.Insts.CoreCmpPartialEqExpiryWindow.eq, same_instant_spec,
    same_period_spec, bind_ok]
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  simp

theorem StopDebt_eq (a b : expiry.StopDebt) :
    expiry.StopDebt.Insts.CoreCmpPartialEqStopDebt.eq a b = ok (decide (a = b)) := by
  obtain ⟨au, ap, al⟩ := a
  obtain ⟨bu, bp, bl⟩ := b
  simp only [expiry.StopDebt.Insts.CoreCmpPartialEqStopDebt.eq]
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  simp

theorem SubscriberHolder_eq (a b : holders.SubscriberHolder) :
    holders.SubscriberHolder.Insts.CoreCmpPartialEqSubscriberHolder.eq a b =
      ok (decide (a = b)) := by
  obtain ⟨ac, ak, au, af, ast, aw, al⟩ := a
  obtain ⟨bc, bk, bu, bf, bst, bw, bl⟩ := b
  simp only [holders.SubscriberHolder.Insts.CoreCmpPartialEqSubscriberHolder.eq,
    TopicRelation_eq, ExpiryWindow_eq, same_instant_spec, bind_ok]
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  simp

theorem TopicAddress_eq (a b : relay.TopicAddress) :
    relay.TopicAddress.Insts.CoreCmpPartialEqTopicAddress.eq a b = ok (decide (a = b)) := by
  obtain ⟨aa, ak, asrv, ai, am, ar⟩ := a
  obtain ⟨ba, bk, bsrv, bi, bm, br⟩ := b
  simp only [relay.TopicAddress.Insts.CoreCmpPartialEqTopicAddress.eq, AuthorityClass_eq]
  by_cases h1 : ak = bk <;> by_cases h2 : asrv = bsrv <;> by_cases h3 : ai = bi <;>
    by_cases h4 : am = bm <;> by_cases h5 : ar = br <;> simp [h1, h2, h3, h4, h5]

theorem TopicCheckRequest_eq (a b : relay.TopicCheckRequest) :
    relay.TopicCheckRequest.Insts.CoreCmpPartialEqTopicCheckRequest.eq a b = ok (decide (a = b)) := by
  obtain ⟨av, atp⟩ := a
  obtain ⟨bv, btp⟩ := b
  simp only [relay.TopicCheckRequest.Insts.CoreCmpPartialEqTopicCheckRequest.eq,
    RelayVersion_eq, TopicAddress_eq, bind_ok]
  by_cases h1 : av = bv <;> simp [h1]

theorem TopicPolicy_eq (a b : relay.TopicPolicy) :
    relay.TopicPolicy.Insts.CoreCmpPartialEqTopicPolicy.eq a b = ok (decide (a = b)) := by
  obtain ⟨av, ar, ai⟩ := a
  obtain ⟨bv, br, bi⟩ := b
  simp only [relay.TopicPolicy.Insts.CoreCmpPartialEqTopicPolicy.eq, RelayVersion_eq]
  by_cases h1 : ar = br <;> by_cases h2 : ai = bi <;> simp [h1, h2]

theorem RelayRequest_eq (a b : relay.RelayRequest) :
    relay.RelayRequest.Insts.CoreCmpPartialEqRelayRequest.eq a b = ok (decide (a = b)) := by
  obtain ⟨av, ak, ala, alk, asi, adi, atp, aw, attl⟩ := a
  obtain ⟨bv, bk, bla, blk, bsi, bdi, btp, bw, bttl⟩ := b
  simp only [relay.RelayRequest.Insts.CoreCmpPartialEqRelayRequest.eq, RelayVersion_eq,
    RelayKind_eq, AuthorityClass_eq, TopicAddress_eq, ExpiryWindow_eq, bind_ok]
  split_ifs <;> simp_all

theorem SubscriptionRelay_eq (a b : relay.SubscriptionRelay) :
    relay.SubscriptionRelay.Insts.CoreCmpPartialEqSubscriptionRelay.eq a b = ok (decide (a = b)) := by
  obtain ⟨av, ac, al, ar, atp, attl, aw⟩ := a
  obtain ⟨bv, bc, bl, br, btp, bttl, bw⟩ := b
  simp only [relay.SubscriptionRelay.Insts.CoreCmpPartialEqSubscriptionRelay.eq, RelayVersion_eq,
    RelayKind_eq, TopicAddress_eq, ExpiryWindow_eq, bind_ok]
  split_ifs <;> simp_all

theorem AttemptTiming_eq (a b : state.AttemptTiming) :
    state.AttemptTiming.Insts.CoreCmpPartialEqAttemptTiming.eq a b = ok (decide (a = b)) := by
  obtain ⟨at1, ad1⟩ := a
  obtain ⟨at2, ad2⟩ := b
  simp only [state.AttemptTiming.Insts.CoreCmpPartialEqAttemptTiming.eq]
  by_cases h1 : at1 = at2 <;> simp [h1]

theorem RemoteAttempt_eq (a b : state.RemoteAttempt) :
    state.RemoteAttempt.Insts.CoreCmpPartialEqRemoteAttempt.eq a b = ok (decide (a = b)) := by
  obtain ⟨aw, ag, ac, ad, ao, al, aseq, ar⟩ := a
  obtain ⟨bw, bg, bc, bd, bo, bl, bseq, br⟩ := b
  simp only [state.RemoteAttempt.Insts.CoreCmpPartialEqRemoteAttempt.eq, RelayKind_eq,
    ExpiryWindow_eq, AttemptPhase_eq, bind_ok]
  split_ifs <;> simp_all

theorem same_window_spec (a b : Option expiry.ExpiryWindow) :
    state.same_window a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [state.same_window, ExpiryWindow_eq]

theorem same_attempt_spec (a b : Option state.RemoteAttempt) :
    state.same_attempt a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [state.same_attempt, RemoteAttempt_eq]

/-! ## `HolderTable` and state `PartialEq` (gap-invariant row equality) -/

/-- The occupied subscriber rows of a `HolderTable`, in slot order, ignoring empty cells. -/
def tableRows {H : Std.Usize} (t : holders.HolderTable H) : List holders.SubscriberHolder :=
  (cells t).filterMap id

theorem tableRows_absHolders {H : Std.Usize} (uriOf : Std.U64 → UPProtocol.Execution.Uri)
    {a b : holders.HolderTable H} (h : tableRows a = tableRows b) :
    absHolders uriOf a = absHolders uriOf b := by
  rw [absHolders_eq, absHolders_eq, absRows_eq_map, absRows_eq_map]
  exact congrArg (List.map (absHolder uriOf)) h

private theorem next_filled_loop_some {H : Std.Usize} (slots : Array holders.HolderSlot H)
    (i : Std.Usize) (h : holders.SubscriberHolder) :
    holders.next_filled_loop slots i (some h) = ok (some h, i) := by
  simp only [holders.next_filled_loop, holders.next_filled_loop.body]
  rw [loop.eq_1]
  by_cases hi : i < H <;> simp [hi, core.option.Option.is_none]

private theorem next_filled_loop_none {H : Std.Usize} (slots : Array holders.HolderSlot H) :
    ∀ (n : Nat) (i : Std.Usize), i.val ≤ H.val → H.val - i.val = n →
      ∃ head? i', holders.next_filled_loop slots i none = ok (head?, i') ∧
        i.val ≤ i'.val ∧ i'.val ≤ H.val ∧
        (i.val < H.val → i.val < i'.val) ∧
        match head? with
        | none => ((rowsOf slots).drop i.val).filterMap id = [] ∧ i'.val = H.val
        | some h => ((rowsOf slots).drop i.val).filterMap id =
            h :: ((rowsOf slots).drop i'.val).filterMap id
  | 0, i, hi, hn => by
    have hge : ¬ i < H := by scalar_tac
    have heq : i.val = H.val := by omega
    have hlen : (rowsOf slots).length = H.val := rowsOf_length slots
    refine ⟨none, i, ?_, Nat.le_refl _, hi, fun h => by omega, ?_, heq⟩
    · simp only [holders.next_filled_loop, holders.next_filled_loop.body]
      rw [loop.eq_1]
      simp [hge]
    · rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, hi, hn => by
    have hlt : i.val < H.val := by omega
    have hlt' : i < H := by scalar_tac
    have hlen : (rowsOf slots).length = H.val := rowsOf_length slots
    have hlt_r : i.val < (rowsOf slots).length := by omega
    have hdrop : (rowsOf slots).drop i.val =
        (rowsOf slots)[i.val] :: (rowsOf slots).drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt_r
    let i1 := core.num.Usize.saturating_add i 1#usize
    have hs : i1.val = i.val + 1 := saturating_succ hlt
    have hstep : holders.next_filled_loop slots i none =
        holders.next_filled_loop slots i1 (rowsOf slots)[i.val] := by
      simp only [holders.next_filled_loop]
      conv_lhs => rw [loop.eq_1]
      simp only [holders.next_filled_loop.body, hlt', ↓reduceIte, core.option.Option.is_none,
        Option.isNone_none, slot_at_eq, lift, bind_ok, i1]
      have hj : (slots.val.map (·.holder))[i.val]?.join = (rowsOf slots)[i.val] :=
        rows_get_join (rowsOf slots) i.val hlt_r
      rw [hj]
    cases hcell : (rowsOf slots)[i.val] with
    | some h =>
      rw [hcell, next_filled_loop_some] at hstep
      refine ⟨some h, i1, hstep, by omega, by omega, fun _ => by omega, ?_⟩
      rw [hdrop, hcell, hs]; rfl
    | none =>
      rw [hcell] at hstep
      obtain ⟨head?, i', hrec, h1, h2, _, hmatch⟩ :=
        next_filled_loop_none slots n i1 (by omega) (by omega)
      refine ⟨head?, i', hstep.trans hrec, by omega, h2, fun _ => by omega, ?_⟩
      have hfm : ((rowsOf slots).drop i.val).filterMap id =
          ((rowsOf slots).drop i1.val).filterMap id := by
        rw [hdrop, hcell, hs]; rfl
      rw [hfm]
      exact hmatch

theorem next_filled_spec {H : Std.Usize} (slots : Array holders.HolderSlot H)
    (i : Std.Usize) (hi : i.val ≤ H.val) :
    ∃ head? i', holders.next_filled slots i = ok (head?, i') ∧
      i.val ≤ i'.val ∧ i'.val ≤ H.val ∧
      (i.val < H.val → i.val < i'.val) ∧
      match head? with
      | none => ((rowsOf slots).drop i.val).filterMap id = [] ∧ i'.val = H.val
      | some h => ((rowsOf slots).drop i.val).filterMap id =
          h :: ((rowsOf slots).drop i'.val).filterMap id :=
  next_filled_loop_none slots (H.val - i.val) i hi rfl

private theorem HolderTable_eq_loop_spec {H : Std.Usize} (a b : holders.HolderTable H) :
    ∀ (n : Nat) (i j : Std.Usize) (same : Bool),
      i.val ≤ H.val → j.val ≤ H.val → (H.val - i.val) + (H.val - j.val) ≤ n →
      holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq_loop a b i j same =
        ok (same && decide (((rowsOf a.slots).drop i.val).filterMap id =
          ((rowsOf b.slots).drop j.val).filterMap id))
  | 0, i, j, same, hi, hj, hle => by
    have hni : ¬ i < H := by scalar_tac
    have hnj : ¬ j < H := by scalar_tac
    have hlena : (rowsOf a.slots).length = H.val := rowsOf_length a.slots
    have hlenb : (rowsOf b.slots).length = H.val := rowsOf_length b.slots
    simp only [holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq_loop,
      holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq_loop.body]
    rw [loop.eq_1]
    simp [hni, hnj, List.drop_eq_nil_of_le (show (rowsOf a.slots).length ≤ i.val by omega),
      List.drop_eq_nil_of_le (show (rowsOf b.slots).length ≤ j.val by omega)]
  | n + 1, i, j, same, hi, hj, hle => by
    cases same with
    | false =>
      simp only [holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq_loop,
        holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq_loop.body]
      rw [loop.eq_1]
      simp
    | true =>
      by_cases hcond : i.val < H.val ∨ j.val < H.val
      · have hlt_or : ((i < H) || (j < H)) = true := by
          rcases hcond with h1 | h2
          · have : i < H := by scalar_tac
            simp [this]
          · have : j < H := by scalar_tac
            simp [this]
        obtain ⟨left, ni, hni, hi_le, hni_le, hni_lt, hleft⟩ := next_filled_spec a.slots i hi
        obtain ⟨right, nj, hnj, hj_le, hnj_le, hnj_lt, hright⟩ := next_filled_spec b.slots j hj
        have hdec : (H.val - ni.val) + (H.val - nj.val) ≤ n := by
          rcases hcond with h1 | h2
          · have := hni_lt h1; omega
          · have := hnj_lt h2; omega
        have hstep : holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq_loop a b i j true =
            holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq_loop a b ni nj
              (match left, right with
              | none, none => true
              | some x, some y => decide (x = y)
              | _, _ => false) := by
          simp only [holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq_loop,
            holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq_loop.body]
          conv_lhs => rw [loop.eq_1]
          simp only [Bool.true_and, hlt_or, ↓reduceIte, hni, hnj, bind_ok]
          cases left <;> cases right <;> simp [SubscriberHolder_eq]
        rw [hstep]
        cases left with
        | none =>
          cases right with
          | none =>
            have ih := HolderTable_eq_loop_spec a b n ni nj true hni_le hnj_le hdec
            rw [ih, hleft.1, hright.1]
            have hlena : (rowsOf a.slots).length = H.val := rowsOf_length a.slots
            have hlenb : (rowsOf b.slots).length = H.val := rowsOf_length b.slots
            rw [List.drop_eq_nil_of_le (show (rowsOf a.slots).length ≤ ni.val by omega),
              List.drop_eq_nil_of_le (show (rowsOf b.slots).length ≤ nj.val by omega)]
            rfl
          | some y =>
            have ih := HolderTable_eq_loop_spec a b n ni nj false hni_le hnj_le hdec
            rw [ih, hleft.1, hright]
            rfl
        | some x =>
          cases right with
          | none =>
            have ih := HolderTable_eq_loop_spec a b n ni nj false hni_le hnj_le hdec
            rw [ih, hleft, hright.1]
            rfl
          | some y =>
            have ih := HolderTable_eq_loop_spec a b n ni nj (decide (x = y)) hni_le hnj_le hdec
            rw [ih, hleft, hright]
            apply congrArg ok
            apply Bool.eq_iff_iff.mpr
            simp
      · have hni : ¬ i < H := by scalar_tac
        have hnj : ¬ j < H := by scalar_tac
        have hlena : (rowsOf a.slots).length = H.val := rowsOf_length a.slots
        have hlenb : (rowsOf b.slots).length = H.val := rowsOf_length b.slots
        simp only [holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq_loop,
          holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq_loop.body]
        rw [loop.eq_1]
        simp [hni, hnj, List.drop_eq_nil_of_le (show (rowsOf a.slots).length ≤ i.val by omega),
          List.drop_eq_nil_of_le (show (rowsOf b.slots).length ≤ j.val by omega)]

theorem HolderTable_eq {H : Std.Usize} (a b : holders.HolderTable H) :
    holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq a b =
      ok (decide (tableRows a = tableRows b)) := by
  have h := HolderTable_eq_loop_spec a b (H.val + H.val) 0#usize 0#usize true
    (by simp) (by simp) (by simp)
  simpa [holders.HolderTable.Insts.CoreCmpPartialEqHolderTable.eq, tableRows, cells, rowsOf] using h

/-- Logical view of `StateParts` replacing the raw slot array by its gap-free `tableRows`. -/
structure StatePartsView where
  now_ms : Std.U64
  holders : List holders.SubscriberHolder
  remote_status : relay.TopicRelation
  established : Option expiry.ExpiryWindow
  promised : expiry.ExpiryWindow
  episode : Std.U64
  next_attempt_id : Std.U64
  current_start : Option state.RemoteAttempt
  active_stop : Option state.RemoteAttempt
  stop_debt : expiry.StopDebt
  next_stop_cmd : Std.U64
  failed : Bool
  remote_pending : Bool
  sequence : Std.U64
  peer_sequence : Option Std.U64
  deriving DecidableEq

/-- Project `StateParts` onto its gap-invariant logical view. -/
def partsView {H : Std.Usize} (p : state.StateParts H) : StatePartsView :=
  { now_ms := p.now_ms
    holders := tableRows p.holders
    remote_status := p.remote_status
    established := p.established
    promised := p.promised
    episode := p.episode
    next_attempt_id := p.next_attempt_id
    current_start := p.current_start
    active_stop := p.active_stop
    stop_debt := p.stop_debt
    next_stop_cmd := p.next_stop_cmd
    failed := p.failed
    remote_pending := p.remote_pending
    sequence := p.sequence
    peer_sequence := p.peer_sequence }

theorem StateParts_eq {H : Std.Usize} (a b : state.StateParts H) :
    state.StateParts.Insts.CoreCmpPartialEqStateParts.eq a b =
      ok (decide (partsView a = partsView b)) := by
  obtain ⟨an, ah, ars, aest, aprom, aep, anid, acs, aas, asd, ansc, af, arp, aseq, apseq⟩ := a
  obtain ⟨bn, bh, brs, best, bprom, bep, bnid, bcs, bas, bsd, bnsc, bf, brp, bseq, bpseq⟩ := b
  simp only [state.StateParts.Insts.CoreCmpPartialEqStateParts.eq, HolderTable_eq,
    TopicRelation_eq, same_window_spec, ExpiryWindow_eq, same_attempt_spec, StopDebt_eq,
    same_instant_spec, bind_ok]
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  simp [partsView]

theorem StatePartsError_eq {H : Std.Usize} (a b : state.StatePartsError H) :
    state.StatePartsError.Insts.CoreCmpPartialEqStatePartsError.eq a b =
      ok (decide (a.refusal = b.refusal ∧ partsView a.parts = partsView b.parts)) := by
  obtain ⟨ar, ap⟩ := a
  obtain ⟨br, bp⟩ := b
  simp only [state.StatePartsError.Insts.CoreCmpPartialEqStatePartsError.eq, StateRefusal_eq,
    StateParts_eq, bind_ok]
  by_cases hr : ar = br <;> simp [hr]

theorem SubscriptionState_eq {H : Std.Usize} (a b : state.SubscriptionState H) :
    state.SubscriptionState.Insts.CoreCmpPartialEqSubscriptionState.eq a b =
      ok (decide (partsView a.parts = partsView b.parts)) := by
  exact StateParts_eq a.parts b.parts

/-! ## `PartialEq::ne` (trait dictionaries) -/

theorem RelayVersion_ne (a b : relay.RelayVersion) :
    relay.RelayVersion.Insts.CoreCmpPartialEqRelayVersion.ne a b = ok (decide (a ≠ b)) := by
  simp [RelayVersion_eq]

theorem TopicRelation_ne (a b : relay.TopicRelation) :
    relay.TopicRelation.Insts.CoreCmpPartialEqTopicRelation.ne a b = ok (decide (a ≠ b)) := by
  simp [TopicRelation_eq]

theorem RelayKind_ne (a b : relay.RelayKind) :
    relay.RelayKind.Insts.CoreCmpPartialEqRelayKind.ne a b = ok (decide (a ≠ b)) := by
  simp [RelayKind_eq]

theorem AuthorityClass_ne (a b : relay.AuthorityClass) :
    relay.AuthorityClass.Insts.CoreCmpPartialEqAuthorityClass.ne a b = ok (decide (a ≠ b)) := by
  simp [AuthorityClass_eq]

theorem TopicError_ne (a b : relay.TopicError) :
    relay.TopicError.Insts.CoreCmpPartialEqTopicError.ne a b = ok (decide (a ≠ b)) := by
  simp [TopicError_eq]

theorem RelayError_ne (a b : relay.RelayError) :
    relay.RelayError.Insts.CoreCmpPartialEqRelayError.ne a b = ok (decide (a ≠ b)) := by
  simp [RelayError_eq]

theorem StatusCodeError_ne (a b : relay.StatusCodeError) :
    relay.StatusCodeError.Insts.CoreCmpPartialEqStatusCodeError.ne a b = ok (decide (a ≠ b)) := by
  simp [StatusCodeError_eq]

theorem AttemptPhase_ne (a b : state.AttemptPhase) :
    state.AttemptPhase.Insts.CoreCmpPartialEqAttemptPhase.ne a b = ok (decide (a ≠ b)) := by
  simp [AttemptPhase_eq]

theorem StateRefusal_ne (a b : state.StateRefusal) :
    state.StateRefusal.Insts.CoreCmpPartialEqStateRefusal.ne a b = ok (decide (a ≠ b)) := by
  simp [StateRefusal_eq]

theorem ResetCaller_ne (a b : state.ResetCaller) :
    state.ResetCaller.Insts.CoreCmpPartialEqResetCaller.ne a b = ok (decide (a ≠ b)) := by
  simp [ResetCaller_eq]

theorem ResetError_ne (a b : state.ResetError) :
    state.ResetError.Insts.CoreCmpPartialEqResetError.ne a b = ok (decide (a ≠ b)) := by
  simp [ResetError_eq]

theorem TableFull_ne (a b : holders.TableFull) :
    holders.TableFull.Insts.CoreCmpPartialEqTableFull.ne a b = ok (decide (a ≠ b)) := by
  simp [TableFull_eq]

theorem ExpiryWindow_ne (a b : expiry.ExpiryWindow) :
    expiry.ExpiryWindow.Insts.CoreCmpPartialEqExpiryWindow.ne a b = ok (decide (a ≠ b)) := by
  simp [ExpiryWindow_eq]

theorem StopDebt_ne (a b : expiry.StopDebt) :
    expiry.StopDebt.Insts.CoreCmpPartialEqStopDebt.ne a b = ok (decide (a ≠ b)) := by
  simp [StopDebt_eq]

theorem SubscriberHolder_ne (a b : holders.SubscriberHolder) :
    holders.SubscriberHolder.Insts.CoreCmpPartialEqSubscriberHolder.ne a b =
      ok (decide (a ≠ b)) := by
  simp [SubscriberHolder_eq]

theorem HolderTable_ne {H : Std.Usize} (a b : holders.HolderTable H) :
    (holders.HolderTable.Insts.CoreCmpPartialEqHolderTable H).ne a b =
      ok (decide (tableRows a ≠ tableRows b)) := by
  simp [HolderTable_eq]

theorem TopicAddress_ne (a b : relay.TopicAddress) :
    relay.TopicAddress.Insts.CoreCmpPartialEqTopicAddress.ne a b = ok (decide (a ≠ b)) := by
  simp [TopicAddress_eq]

theorem TopicCheckRequest_ne (a b : relay.TopicCheckRequest) :
    relay.TopicCheckRequest.Insts.CoreCmpPartialEqTopicCheckRequest.ne a b = ok (decide (a ≠ b)) := by
  simp [TopicCheckRequest_eq]

theorem TopicPolicy_ne (a b : relay.TopicPolicy) :
    relay.TopicPolicy.Insts.CoreCmpPartialEqTopicPolicy.ne a b = ok (decide (a ≠ b)) := by
  simp [TopicPolicy_eq]

theorem RelayRequest_ne (a b : relay.RelayRequest) :
    relay.RelayRequest.Insts.CoreCmpPartialEqRelayRequest.ne a b = ok (decide (a ≠ b)) := by
  simp [RelayRequest_eq]

theorem SubscriptionRelay_ne (a b : relay.SubscriptionRelay) :
    relay.SubscriptionRelay.Insts.CoreCmpPartialEqSubscriptionRelay.ne a b = ok (decide (a ≠ b)) := by
  simp [SubscriptionRelay_eq]

theorem AttemptTiming_ne (a b : state.AttemptTiming) :
    state.AttemptTiming.Insts.CoreCmpPartialEqAttemptTiming.ne a b = ok (decide (a ≠ b)) := by
  simp [AttemptTiming_eq]

theorem RemoteAttempt_ne (a b : state.RemoteAttempt) :
    state.RemoteAttempt.Insts.CoreCmpPartialEqRemoteAttempt.ne a b = ok (decide (a ≠ b)) := by
  simp [RemoteAttempt_eq]

theorem StateParts_ne {H : Std.Usize} (a b : state.StateParts H) :
    (state.StateParts.Insts.CoreCmpPartialEqStateParts H).ne a b =
      ok (decide (partsView a ≠ partsView b)) := by
  simp [StateParts_eq]

theorem StatePartsError_ne {H : Std.Usize} (a b : state.StatePartsError H) :
    (state.StatePartsError.Insts.CoreCmpPartialEqStatePartsError H).ne a b =
      ok (decide (¬ (a.refusal = b.refusal ∧ partsView a.parts = partsView b.parts))) := by
  simp [StatePartsError_eq]

theorem SubscriptionState_ne {H : Std.Usize} (a b : state.SubscriptionState H) :
    (state.SubscriptionState.Insts.CoreCmpPartialEqSubscriptionState H).ne a b =
      ok (decide (partsView a.parts ≠ partsView b.parts)) := by
  simp [SubscriptionState_eq]

end UpSubscriptionCore
