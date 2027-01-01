-- SPDX-License-Identifier: Apache-2.0
import UpSubscriptionCore.State

/-!
# Value semantics: `PartialEq` and derived `Clone`

Every extracted `PartialEq::eq`, derived or manual, is propositional equality (`decide (a = b)`), so `Eq` is lawful.
Every derived `Clone` of a `Copy` type is the identity. `HolderTable`, `SubscriptionState`,
`RemoteAttempt`, `StateParts`, `StatePartsError` and `SubscriptionRelay` are neither `Copy` nor
`Clone`; their caller-only `PartialEq` is compiled out of the model.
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

/-! ## `PartialEq` -/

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
  by_cases h1 : ae = be <;> by_cases h2 : ap = bp <;> simp [h1, h2]

theorem StopDebt_eq (a b : expiry.StopDebt) :
    expiry.StopDebt.Insts.CoreCmpPartialEqStopDebt.eq a b = ok (decide (a = b)) := by
  obtain ⟨au, ap, al⟩ := a
  obtain ⟨bu, bp, bl⟩ := b
  simp only [expiry.StopDebt.Insts.CoreCmpPartialEqStopDebt.eq]
  by_cases h1 : au = bu <;> by_cases h2 : ap = bp <;> by_cases h3 : al = bl <;> simp [h1, h2, h3]

theorem SubscriberHolder_eq (a b : holders.SubscriberHolder) :
    holders.SubscriberHolder.Insts.CoreCmpPartialEqSubscriberHolder.eq a b =
      ok (decide (a = b)) := by
  obtain ⟨ac, ak, au, af, ast, aw, al⟩ := a
  obtain ⟨bc, bk, bu, bf, bst, bw, bl⟩ := b
  simp only [holders.SubscriberHolder.Insts.CoreCmpPartialEqSubscriberHolder.eq,
    TopicRelation_eq, ExpiryWindow_eq, same_instant_spec, bind_ok]
  by_cases h1 : ac = bc <;> by_cases h2 : ak = bk <;> by_cases h3 : au = bu <;>
    by_cases h4 : af = bf <;> by_cases h5 : ast = bst <;> by_cases h6 : aw = bw <;>
    by_cases h7 : al = bl <;> simp [h1, h2, h3, h4, h5, h6, h7]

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

end UpSubscriptionCore
