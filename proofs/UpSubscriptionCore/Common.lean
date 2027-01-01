-- SPDX-License-Identifier: Apache-2.0
import UpSubscriptionCore.Funs
import UPProtocol.Spec.Execution.Subscription

/-!
# Shared abstractions and slot-array lemmas for `up-subscription-core`

Each Rust value type is mapped to the frozen specification type it refines. Enumerations
map bijectively (`absPhase`, `absKind`, ...), so no theorem needs a code-validity hypothesis.
Authority names are unbounded strings in the specification; Rust carries their `validHost`
class (`classify`) and a canonical key. Authority keys stand for names through a map `hostOf`,
and caller keys for canonical caller URIs through a map `uriOf`, both supplied by the shell;
theorems that compare keys assume the map is injective.

The core is wire-neutral: it builds no bytes, so nothing here mentions a serialized
format. A holder table of capacity `H` is a list of `H` cells; `cells` reads it as a list
of optional rows and `absHolders` keeps the present rows in order. `slot_at_eq`,
`put_slot_spec` and `saturating_succ` are the facts every bounded table loop needs.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Execution UPProtocol.Execution.Subscription

namespace UpSubscriptionCore

deriving instance DecidableEq for relay.RelayVersion
deriving instance DecidableEq for relay.TopicRelation
deriving instance DecidableEq for relay.RelayKind
deriving instance DecidableEq for relay.AuthorityClass
deriving instance DecidableEq for relay.TopicError
deriving instance DecidableEq for relay.RelayError
deriving instance DecidableEq for relay.StatusCodeError
deriving instance DecidableEq for state.AttemptPhase
deriving instance DecidableEq for state.StateRefusal
deriving instance DecidableEq for state.ResetCaller
deriving instance DecidableEq for state.ResetError
deriving instance DecidableEq for expiry.ExpiryWindow
deriving instance DecidableEq for expiry.StopDebt
deriving instance DecidableEq for holders.SubscriberHolder
deriving instance DecidableEq for relay.TopicAddress
deriving instance DecidableEq for relay.TopicCheckRequest
deriving instance DecidableEq for relay.TopicPolicy
deriving instance DecidableEq for relay.RelayRequest
deriving instance DecidableEq for relay.SubscriptionRelay
deriving instance DecidableEq for state.AttemptTiming
deriving instance DecidableEq for state.RemoteAttempt

/-- Rust `RelayVersion` as spec `Version`. -/
def absVersion : relay.RelayVersion → Version
  | .V3 => .v3
  | .V4 => .v4

/-- Spec `Version` as Rust `RelayVersion`. -/
def ofVersion : Version → relay.RelayVersion
  | .v3 => .V3
  | .v4 => .V4

@[simp] theorem absVersion_ofVersion (v : Version) : absVersion (ofVersion v) = v := by
  cases v <;> rfl

@[simp] theorem ofVersion_absVersion (v : relay.RelayVersion) : ofVersion (absVersion v) = v := by
  cases v <;> rfl

/-- Rust `TopicRelation` as spec `Relation`. -/
def absRelation : relay.TopicRelation → Relation
  | .Off => .off
  | .Pending => .pending
  | .Active => .active

/-- Spec `Relation` as Rust `TopicRelation`. -/
def ofRelation : Relation → relay.TopicRelation
  | .off => .Off
  | .pending => .Pending
  | .active => .Active

@[simp] theorem absRelation_ofRelation (r : Relation) : absRelation (ofRelation r) = r := by
  cases r <;> rfl

@[simp] theorem ofRelation_absRelation (r : relay.TopicRelation) :
    ofRelation (absRelation r) = r := by
  cases r <;> rfl

/-- Rust `RelayKind` as spec `Kind`. -/
def absKind : relay.RelayKind → Kind
  | .Subscribe => .start
  | .Unsubscribe => .stop

/-- Spec `Kind` as Rust `RelayKind`. -/
def ofKind : Kind → relay.RelayKind
  | .start => .Subscribe
  | .stop => .Unsubscribe

@[simp] theorem absKind_ofKind (k : Kind) : absKind (ofKind k) = k := by cases k <;> rfl

@[simp] theorem ofKind_absKind (k : relay.RelayKind) : ofKind (absKind k) = k := by
  cases k <;> rfl

/-- Rust `AttemptPhase` as spec `Phase`. -/
def absPhase : state.AttemptPhase → Phase
  | .Live => .live
  | .TimedOut => .timedOut
  | .Queued => .queued
  | .Superseded => .superseded

/-- Spec `Phase` as Rust `AttemptPhase`. -/
def ofPhase : Phase → state.AttemptPhase
  | .live => .Live
  | .timedOut => .TimedOut
  | .queued => .Queued
  | .superseded => .Superseded

@[simp] theorem absPhase_ofPhase (p : Phase) : absPhase (ofPhase p) = p := by cases p <;> rfl

@[simp] theorem ofPhase_absPhase (p : state.AttemptPhase) : ofPhase (absPhase p) = p := by
  cases p <;> rfl

/-- Rust `ExpiryWindow` as spec `Options`. -/
def absOptions (w : expiry.ExpiryWindow) : Options :=
  { expiry := w.expiry_ms.map (·.val)
    period := w.period_ms.map fun p => UInt32.ofNat p.val }

/-- The `validHost` class of an authority name, as carried by Rust `AuthorityClass`. -/
def classify (host : String) : relay.AuthorityClass :=
  if host = "" then .Local
  else if host = "*" then .Wildcard
  else if validHost host then .Named
  else .Invalid

theorem validHost_empty : validHost "" = true := by decide

theorem validHost_wildcard : validHost "*" = true := by decide

/-- A Rust `TopicAddress` describes spec topic `u`. -/
structure TopicMatches (t : relay.TopicAddress) (u : Uri) : Prop where
  authority : t.authority = classify u.host
  service : t.service.val = u.service.toNat
  instanceId : t.instance_id.val = u.instanceId.toNat
  major : t.major.val = u.major.toNat
  resource : t.resource.val = u.resource.toNat

/-- The spec topic a Rust `TopicAddress` names, its authority key read through `hostOf`. -/
def absTopic (hostOf : Std.U64 → String) (t : relay.TopicAddress) : Uri :=
  ⟨hostOf t.authority_key, UInt16.ofNat t.service.val, UInt16.ofNat t.instance_id.val,
    UInt8.ofNat t.major.val, UInt16.ofNat t.resource.val⟩

/-- A Rust topic that describes `u`, with a key that names the authority of `u`, is `u`. -/
theorem absTopic_eq {hostOf : Std.U64 → String} {t : relay.TopicAddress} {u : Uri}
    (hkey : hostOf t.authority_key = u.host) (ht : TopicMatches t u) : absTopic hostOf t = u := by
  obtain ⟨_, hsrv, hinst, hmaj, hres⟩ := ht
  unfold absTopic
  rw [hkey, hsrv, hinst, hmaj, hres]
  simp

/-- A Rust `SubscriberHolder` as spec `Holder`, its caller key read through `uriOf`. -/
def absHolder (uriOf : Std.U64 → Uri) (h : holders.SubscriberHolder) : Holder :=
  { client := h.client_id.val
    uri := uriOf h.caller_key
    status := absRelation h.status
    options := absOptions h.window
    last := h.last_sample_ms.map (·.val) }

/-- The cells of a table, in slot order, as optional rows. -/
def cells {H : Std.Usize} (t : holders.HolderTable H) : List (Option holders.SubscriberHolder) :=
  t.slots.val.map (·.holder)

/-- The populated slots of a `HolderTable`, in slot order, as the spec holder list. -/
def absHolders {H : Std.Usize} (uriOf : Std.U64 → Uri) (t : holders.HolderTable H) : List Holder :=
  (cells t).filterMap (Option.map (absHolder uriOf))

/-- A Rust `RemoteAttempt` as spec `Call`. -/
def absCall (a : state.RemoteAttempt) : Call :=
  { id := a.wire_id.val
    episode := a.generation.val
    kind := absKind a.command
    due := a.retry_due_ms.val
    options := absOptions a.options
    phase := absPhase a.lifecycle
    seq := a.transport_sequence.val
    rpcDue := a.request_deadline_ms.val }

theorem sat_add_val {ty : UScalarTy} (x y : UScalar ty) :
    (UScalar.saturating_add x y).val = min (UScalar.max ty) (x.val + y.val) := by
  simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : UScalar.max ty = 2 ^ ty.numBits - 1 := by simp [UScalar.max]
  have hp : 0 < 2 ^ ty.numBits := Nat.two_pow_pos _
  omega

/-- `saturating_add i 1` never saturates below a `usize` bound. -/
theorem saturating_succ {i n : Std.Usize} (h : i.val < n.val) :
    (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
  change (UScalar.saturating_add i 1#usize).val = _
  have hn : n.val ≤ Usize.max := by scalar_tac
  rw [sat_add_val, UScalar.max_USize_eq]
  simp
  omega

/-- Reading cell `i` of a cell array yields its row, or nothing past the end. -/
theorem slot_at_eq {H : Std.Usize} (slots : Array holders.HolderSlot H) (i : Std.Usize) :
    holders.slot_at slots i = ok ((slots.val.map (·.holder))[i.val]?.join) := by
  unfold holders.slot_at
  simp only [lift, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok,
    Array.val_to_slice, List.getElem?_map]
  rcases h : slots.val[i.val]? with _ | c <;> simp

/-- `List.set_opt l i (some v)` equals `l.set i v`. -/
theorem list_set_opt_some {α : Type} : ∀ (l : List α) (i : Nat) (v : α),
    l.set_opt i (some v) = l.set i v
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | hd :: tl, i + 1, v => by
    simp only [List.set_opt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, List.set_cons_succ]
    exact congrArg (hd :: ·) (list_set_opt_some tl i v)

theorem list_set_opt_none {α : Type} : ∀ (l : List α) (i : Nat), l.set_opt i none = l
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: xs, i + 1 => by simp [List.set_opt, list_set_opt_none xs i]

theorem write_back_val {α : Type} {n : Std.Usize} (a : Array α n) (sl : Slice α) (hsl : sl.val = a.val)
    (i : Std.Usize) (x : Option α) :
    (Array.from_slice a (sl.set_opt i x)).val = a.val.set_opt i.val x := by
  rw [Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, hsl])]
  simp [Slice.set_opt_val_eq, hsl]

/-- Writing cell `i` replaces its row; an index past the end changes nothing. -/
theorem put_slot_eq {H : Std.Usize} (slots : Array holders.HolderSlot H) (i : Std.Usize)
    (y : Option holders.SubscriberHolder) :
    ∃ r, holders.put_slot slots i y = ok r ∧
      r.val = slots.val.set i.val { holder := y } := by
  unfold holders.put_slot
  simp only [lift, bind_ok, Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq]
  by_cases hi : i.val < slots.val.length
  · simp [List.getElem?_eq_getElem hi]
    exact list_set_opt_some _ _ _
  · have hge : slots.val.length ≤ i.val := by omega
    simp [List.getElem?_eq_none hge]
    rw [list_set_opt_none, List.set_eq_of_length_le hge]

theorem put_slot_spec {H : Std.Usize} (slots : Array holders.HolderSlot H) (i : Std.Usize)
    (y : Option holders.SubscriberHolder) :
    ∃ r, holders.put_slot slots i y = ok r ∧
      r.val.map (·.holder) = (slots.val.map (·.holder)).set i.val y := by
  obtain ⟨r, hr, hv⟩ := put_slot_eq slots i y
  exact ⟨r, hr, by rw [hv, List.map_set]⟩
