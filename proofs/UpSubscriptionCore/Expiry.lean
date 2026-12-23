-- SPDX-License-Identifier: Apache-2.0
import UpSubscriptionCore.Common

/-!
# `expiry`: lifetimes, coverage and merges against `UPProtocol.Spec.Execution.Subscription`
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Execution UPProtocol.Execution.Subscription

namespace UpSubscriptionCore

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

theorem ExpiryWindow_unbounded_spec :
    ∃ w, expiry.ExpiryWindow.impl.unbounded = ok w ∧ absOptions w = ({} : Options) :=
  ⟨{ expiry_ms := none, period_ms := none }, rfl, rfl⟩

/-- The reset value of the stop summary: no unresolved, pending or confirmed stop. -/
theorem StopDebt_cleared_spec :
    expiry.StopDebt.impl.cleared =
      ok { unresolved := false, pending_stop_count := 0#u32, latest_confirmed := false } := rfl

theorem u32_ofNat_le_iff (a b : Std.U32) : UInt32.ofNat a.val ≤ UInt32.ofNat b.val ↔ a.val ≤ b.val := by
  have ha : a.val < 2 ^ 32 := by scalar_tac
  have hb : b.val < 2 ^ 32 := by scalar_tac
  rw [UInt32.le_iff_toNat_le]
  simp [UInt32.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ExpiryWindow_is_alive_spec (w : expiry.ExpiryWindow) (now_ms : Std.U64) :
    expiry.ExpiryWindow.impl.is_alive w now_ms = ok (alive now_ms.val (absOptions w)) := by
  obtain ⟨e, p⟩ := w
  cases e with
  | none => simp [expiry.ExpiryWindow.impl.is_alive, alive, absOptions]
  | some limit =>
    by_cases h : limit.val < now_ms.val
    · have h1 : now_ms > limit := by scalar_tac
      have h2 : ¬ now_ms.val ≤ limit.val := by omega
      simp [expiry.ExpiryWindow.impl.is_alive, alive, absOptions, h1, h2]
    · have h1 : ¬ now_ms > limit := by scalar_tac
      have h2 : now_ms.val ≤ limit.val := by omega
      simp [expiry.ExpiryWindow.impl.is_alive, alive, absOptions, h1, h2]

theorem ExpiryWindow_covers_spec (shared desired : expiry.ExpiryWindow) :
    expiry.ExpiryWindow.impl.covers shared desired =
      ok (covers (absOptions shared) (absOptions desired)) := by
  obtain ⟨se, sp⟩ := shared
  obtain ⟨de, dp⟩ := desired
  cases se <;> cases de <;> cases sp <;> cases dp <;>
    simp [expiry.ExpiryWindow.impl.covers, covers, absOptions, u32_ofNat_le_iff] <;>
    (try split_ifs) <;> (try simp_all) <;> scalar_tac

theorem u32_min_left (a b : Std.U32) (h : a.val ≤ b.val) :
    UInt32.ofNat a.val ⊓ UInt32.ofNat b.val = UInt32.ofNat a.val := by
  have : UInt32.ofNat a.val ≤ UInt32.ofNat b.val := (u32_ofNat_le_iff a b).mpr h
  change (if UInt32.ofNat a.val ≤ UInt32.ofNat b.val then _ else _) = _
  simp [this]

theorem u32_min_right (a b : Std.U32) (h : ¬ a.val ≤ b.val) :
    UInt32.ofNat a.val ⊓ UInt32.ofNat b.val = UInt32.ofNat b.val := by
  have : ¬ UInt32.ofNat a.val ≤ UInt32.ofNat b.val := fun h' => h ((u32_ofNat_le_iff a b).mp h')
  change (if UInt32.ofNat a.val ≤ UInt32.ofNat b.val then _ else _) = _
  simp [this]

theorem ExpiryWindow_merge_spec (first second : expiry.ExpiryWindow) (h : Holder)
    (hh : h.options = absOptions second) :
    ∃ out,
      expiry.ExpiryWindow.impl.merge first second = ok out ∧
      absOptions out = mergeOptions (absOptions first) h := by
  obtain ⟨fe, fp⟩ := first
  obtain ⟨se, sp⟩ := second
  simp only [mergeOptions, hh, absOptions]
  cases fe <;> cases se <;> cases fp <;> cases sp <;>
    simp [expiry.ExpiryWindow.impl.merge] <;>
    (try split_ifs) <;> (try simp only [bind_ok]) <;> refine ⟨_, rfl, ?_⟩ <;>
    simp_all [u32_min_left, u32_min_right] <;> omega

end UpSubscriptionCore
