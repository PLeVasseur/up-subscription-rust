-- SPDX-License-Identifier: Apache-2.0
import UpSubscriptionCore.Common

/-!
# `relay`: refinement of `UPProtocol.Spec.Execution.SubscriptionWire`

Every statement has the shape `∃ out, f args = ok out ∧ P out`: the extracted function returns
without panic, overflow or divergence, and its result is the frozen specification's value.
The core is wire-neutral: a relay carries its method payload as typed values, and
`SubscriptionRelay_try_build_spec` proves that they determine the spec's field list
`fields v u k o` exactly: the topic of field 1 is `absTopic hostOf r.topic`, read from the
returned relay and not from the request. Rendering those fields as bytes is the shell wire binding's job.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Execution UPProtocol.Execution.Subscription

namespace UpSubscriptionCore

private theorem uint16_eq_iff (a b : UInt16) : a = b ↔ a.toNat = b.toNat := by
  constructor
  · exact congrArg UInt16.toNat
  · intro h
    cases a with | ofBitVec av =>
    cases b with | ofBitVec bv =>
    exact congrArg UInt16.ofBitVec (BitVec.eq_of_toNat_eq h)

private theorem uint8_eq_iff (a b : UInt8) : a = b ↔ a.toNat = b.toNat := by
  constructor
  · exact congrArg UInt8.toNat
  · intro h
    cases a with | ofBitVec av =>
    cases b with | ofBitVec bv =>
    exact congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq h)

private theorem u16_bne_eq (a c1 : Std.U16) (b c2 : UInt16)
    (h : a.val = b.toNat) (hc : c1.val = c2.toNat) :
    (a != c1) = (b != c2) := by
  simp only [bne]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, UScalar.eq_equiv, uint16_eq_iff, h, hc]

private theorem u8_bne_eq (a c1 : Std.U8) (b c2 : UInt8)
    (h : a.val = b.toNat) (hc : c1.val = c2.toNat) :
    (a != c1) = (b != c2) := by
  simp only [bne]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, UScalar.eq_equiv, uint8_eq_iff, h, hc]

/-! ## Authority classes -/

theorem classify_local_iff (h : String) : classify h = .Local ↔ h = "" := by
  unfold classify
  by_cases h1 : h = "" <;> by_cases h2 : h = "*" <;> by_cases h3 : validHost h = true <;> simp_all

theorem classify_wildcard_iff (h : String) : classify h = .Wildcard ↔ h = "*" := by
  unfold classify
  by_cases h1 : h = "" <;> by_cases h2 : h = "*" <;> by_cases h3 : validHost h = true <;> simp_all

theorem classify_invalid_iff (h : String) : classify h = .Invalid ↔ validHost h = false := by
  unfold classify
  by_cases h1 : h = ""
  · subst h1; simp [validHost_empty]
  · by_cases h2 : h = "*"
    · subst h2; simp [validHost_wildcard]
    · by_cases h3 : validHost h = true <;> simp_all

theorem classify_named_iff (h : String) :
    classify h = .Named ↔ (validHost h && h != "" && h != "*") = true := by
  unfold classify
  by_cases h1 : h = ""
  · subst h1; simp
  · by_cases h2 : h = "*"
    · subst h2; simp
    · by_cases h3 : validHost h = true <;> simp_all

theorem classify_cases (h : String) :
    (classify h = .Local ∧ h = "") ∨ (classify h = .Wildcard ∧ h = "*") ∨
    (classify h = .Named ∧ validHost h = true ∧ h ≠ "" ∧ h ≠ "*") ∨
    (classify h = .Invalid ∧ validHost h = false ∧ h ≠ "" ∧ h ≠ "*") := by
  unfold classify
  by_cases h1 : h = ""
  · simp [h1]
  · by_cases h2 : h = "*"
    · simp [h2]
    · cases h3 : validHost h <;> simp [h1, h2]

/-! ## Enumerations -/

theorem RelayVersion_major_spec (v : relay.RelayVersion) :
    ∃ m, relay.RelayVersion.impl.major v = ok m ∧
      m.val = (if absVersion v == .v3 then (3 : UInt8) else 4).toNat := by
  cases v <;> exact ⟨_, rfl, rfl⟩

theorem RelayKind_method_resource_spec (k : relay.RelayKind) :
    ∃ r, relay.RelayKind.impl.method_resource k = ok r ∧
      r.val = (if absKind k == .start then (1 : UInt16) else 2).toNat := by
  cases k <;> exact ⟨_, rfl, rfl⟩

theorem RelayKind_admits_window_spec (k : relay.RelayKind) (w : expiry.ExpiryWindow) :
    relay.RelayKind.impl.admits_window k w = ok ((absOptions w).validFor (absKind k)) := by
  cases k with
  | Unsubscribe => simp [relay.RelayKind.impl.admits_window, Options.validFor, absKind]
  | Subscribe =>
    unfold relay.RelayKind.impl.admits_window Options.validFor absOptions absKind maxTimestamp
    cases w.expiry_ms with
    | none => simp
    | some ms =>
      by_cases hgt : ms > relay.MAX_TIMESTAMP_MS
      · have hgt' : ms.val > 253402300799999 := by
          simp [relay.MAX_TIMESTAMP_MS] at hgt; scalar_tac
        simp [hgt, show ¬ ms.val ≤ 253402300799999 by omega]
      · have hle' : ms.val ≤ 253402300799999 := by
          simp [relay.MAX_TIMESTAMP_MS] at hgt; scalar_tac
        simp [hgt, hle']

theorem TopicRelation_code_spec (r : relay.TopicRelation) (v : relay.RelayVersion) :
    ∃ t, relay.TopicRelation.impl.code r v = ok t ∧ t.val = tag (absVersion v) (absRelation r) := by
  cases v <;> cases r <;> exact ⟨_, rfl, rfl⟩

theorem TopicRelation_from_code_spec (v : relay.RelayVersion) (field : Option Std.U64) :
    ∃ out,
      relay.TopicRelation.impl.from_code v field = ok out ∧
      out.map absRelation = decode (absVersion v) (field.map (·.val)) := by
  cases v with
  | V3 =>
    cases field with
    | none => exact ⟨some .Off, rfl, rfl⟩
    | some n =>
      unfold relay.TopicRelation.impl.from_code decode tag absVersion
      simp only [Option.map_some, Option.getD_some]
      by_cases h0 : n = 0#u64
      · subst h0; exact ⟨some .Off, rfl, rfl⟩
      · by_cases h1 : n = 1#u64
        · subst h1; exact ⟨some .Pending, rfl, rfl⟩
        · by_cases h2 : n = 2#u64
          · subst h2; exact ⟨some .Active, rfl, rfl⟩
          · have hv0 : n.val ≠ 0 := fun h => h0 (by scalar_tac)
            have hv1 : n.val ≠ 1 := fun h => h1 (by scalar_tac)
            have hv2 : n.val ≠ 2 := fun h => h2 (by scalar_tac)
            refine ⟨none, ?_, by simp [hv0, hv1, hv2]⟩
            split
            · exact (h0 rfl).elim
            · exact (h1 rfl).elim
            · exact (h2 rfl).elim
            · rfl
  | V4 =>
    cases field with
    | none => exact ⟨none, rfl, rfl⟩
    | some n =>
      unfold relay.TopicRelation.impl.from_code decode tag absVersion
      simp only [Option.map_some, Option.getD_some]
      by_cases h1 : n = 1#u64
      · subst h1; exact ⟨some .Off, rfl, rfl⟩
      · by_cases h2 : n = 2#u64
        · subst h2; exact ⟨some .Pending, rfl, rfl⟩
        · by_cases h3 : n = 3#u64
          · subst h3; exact ⟨some .Active, rfl, rfl⟩
          · have hv1 : n.val ≠ 1 := fun h => h1 (by scalar_tac)
            have hv2 : n.val ≠ 2 := fun h => h2 (by scalar_tac)
            have hv3 : n.val ≠ 3 := fun h => h3 (by scalar_tac)
            refine ⟨none, ?_, by simp [hv1, hv2, hv3]⟩
            split
            · exact (h1 rfl).elim
            · exact (h2 rfl).elim
            · exact (h3 rfl).elim
            · rfl

/-! ## Validity checks -/

/-- Default remote request TTL matches spec `relay`'s default (300,000 ms) and passes `validTTL`. -/
theorem DEFAULT_RELAY_TTL_MS_spec :
    validTTL relay.DEFAULT_RELAY_TTL_MS.val = true ∧
      relay.DEFAULT_RELAY_TTL_MS.val = 300000 :=
  ⟨by unfold relay.DEFAULT_RELAY_TTL_MS; decide, by unfold relay.DEFAULT_RELAY_TTL_MS; decide⟩

theorem is_valid_ttl_spec (ttl : Std.U64) :
    relay.is_valid_ttl ttl = ok (validTTL ttl.val) := by
  unfold relay.is_valid_ttl validTTL relay.MAX_RELAY_TTL_MS
  by_cases h0 : ttl > 0#u64
  · have h0' : 0 < ttl.val := by scalar_tac
    by_cases h1 : ttl <= 4294967295#u64
    · have h1' : ttl.val ≤ 4294967295 := by scalar_tac
      simp [h0, h1, h0', h1']
    · have h1' : ¬ ttl.val ≤ 4294967295 := by scalar_tac
      simp [h0, h1, h0', h1']
  · have h0' : ¬ 0 < ttl.val := by scalar_tac
    simp [h0, h0']

theorem AuthorityClass_is_valid_host_spec (h : String) :
    relay.AuthorityClass.impl.is_valid_host (classify h) = ok (validHost h) := by
  unfold classify
  by_cases h1 : h = "" <;> by_cases h2 : h = "*" <;> cases h3 : validHost h <;>
    simp_all [relay.AuthorityClass.impl.is_valid_host, validHost_empty, validHost_wildcard]

theorem AuthorityClass_is_local_spec (h : String) :
    relay.AuthorityClass.impl.is_local (classify h) = ok (h == "") := by
  unfold classify
  by_cases h1 : h = "" <;> by_cases h2 : h = "*" <;> cases h3 : validHost h <;>
    simp_all [relay.AuthorityClass.impl.is_local, validHost_empty, validHost_wildcard]

theorem AuthorityClass_is_wildcard_spec (h : String) :
    relay.AuthorityClass.impl.is_wildcard (classify h) = ok (h == "*") := by
  unfold classify
  by_cases h1 : h = "" <;> by_cases h2 : h = "*" <;> cases h3 : validHost h <;>
    simp_all [relay.AuthorityClass.impl.is_wildcard, validHost_empty, validHost_wildcard]

theorem AuthorityClass_is_named_spec (h : String) :
    relay.AuthorityClass.impl.is_named (classify h) = ok (validHost h && h != "" && h != "*") := by
  unfold classify
  by_cases h1 : h = "" <;> by_cases h2 : h = "*" <;> cases h3 : validHost h <;>
    simp_all [relay.AuthorityClass.impl.is_named, validHost_empty, validHost_wildcard]

theorem TopicCheckRequest_is_valid_spec (req : relay.TopicCheckRequest) (u : Uri)
    (ht : TopicMatches req.topic u) :
    relay.TopicCheckRequest.impl.is_valid req = ok (validTopic (absVersion req.version) u) := by
  obtain ⟨hauth, hsrv, hinst, hmaj, hres⟩ := ht
  have heqInst0 : (req.topic.instance_id != 0#u16) = (u.instanceId != 0) :=
    u16_bne_eq _ 0#u16 u.instanceId 0 hinst (by decide)
  have heqSrv : (req.topic.service != 65535#u16) = (u.service != 65535) :=
    u16_bne_eq _ 65535#u16 u.service 65535 hsrv (by decide)
  have heqInstW : (req.topic.instance_id != 65535#u16) = (u.instanceId != 65535) :=
    u16_bne_eq _ 65535#u16 u.instanceId 65535 hinst (by decide)
  have heqMaj : (req.topic.major != 255#u8) = (u.major != 255) :=
    u8_bne_eq _ 255#u8 u.major 255 hmaj (by decide)
  have heqResW : (req.topic.resource != 65535#u16) = (u.resource != 65535) :=
    u16_bne_eq _ 65535#u16 u.resource 65535 hres (by decide)
  have hge : decide (req.topic.resource ≥ 32768#u16) = decide (u.resource ≥ 32768) := by
    simp only [decide_eq_decide, ge_iff_le, UScalar.le_equiv, UInt16.le_iff_toNat_le, hres]
    rfl
  unfold relay.TopicCheckRequest.impl.is_valid
  rw [hauth, AuthorityClass_is_valid_host_spec, AuthorityClass_is_wildcard_spec]
  cases hv : req.version
  · simp only [bind_ok, absVersion, validTopic, Uri.topic, Uri.concrete, Uri.valid]
    rw [heqInst0, heqSrv, heqResW, hge, heqInstW, heqMaj]
    apply congrArg ok
    simp only [bne]
    generalize validHost u.host = b1
    generalize (u.host == "*") = b2
    generalize (u.instanceId == 0) = b3
    generalize (u.service == 65535) = b4
    generalize decide (u.resource ≥ 32768) = b5
    generalize (u.resource == 65535) = b6
    generalize (u.instanceId == 65535) = b7
    generalize (u.major == 255) = b8
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
      cases b7 <;> cases b8 <;> decide
  · simp only [bind_ok, absVersion, validTopic, Uri.valid, AuthorityClass_is_local_spec]
    rw [heqInst0, heqSrv, heqResW, hge]
    apply congrArg ok
    simp only [bne]
    generalize validHost u.host = b1
    generalize (u.host == "*") = b2
    generalize (u.instanceId == 0) = b3
    generalize (u.service == 65535) = b4
    generalize decide (u.resource ≥ 32768) = b5
    generalize (u.resource == 65535) = b6
    generalize (u.host == "") = b7
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
      cases b7 <;> decide

/-- The rule a `TopicError` names, stated on the spec topic. -/
def TopicBroken (v : Version) (u : Uri) : relay.TopicError → Prop
  | .InvalidAuthority => validHost u.host = false
  | .WildcardAuthority => u.host = "*"
  | .LocalAuthority => v = .v4 ∧ u.host = ""
  | .ZeroInstance => u.instanceId.toNat = 0
  | .WildcardInstance => v = .v3 ∧ u.instanceId.toNat = 65535
  | .WildcardService => u.service.toNat = 65535
  | .WildcardMajor => v = .v3 ∧ u.major.toNat = 255
  | .MethodResource => u.resource.toNat < 32768
  | .WildcardResource => u.resource.toNat = 65535

/-- `validate` and `is_valid` always give the same answer. -/
theorem TopicCheckRequest_validate_agrees (req : relay.TopicCheckRequest) :
    ∃ res b, relay.TopicCheckRequest.impl.validate req = ok res ∧
      relay.TopicCheckRequest.impl.is_valid req = ok b ∧
      (match res with | .Ok _ => b = true | .Err _ => b = false) := by
  obtain ⟨v, a, key, svc, inst, maj, res⟩ := req
  unfold relay.TopicCheckRequest.impl.validate relay.TopicCheckRequest.impl.is_valid
  have hlt : decide (res ≥ 32768#u16) = !decide (res < 32768#u16) := by
    by_cases h : res < 32768#u16
    · have : ¬ res ≥ 32768#u16 := by scalar_tac
      simp [h, this]
    · have : res ≥ 32768#u16 := by scalar_tac
      simp [h, this]
  cases v <;> cases a <;>
    simp only [relay.AuthorityClass.impl.is_valid_host, relay.AuthorityClass.impl.is_wildcard,
      relay.AuthorityClass.impl.is_local, bind_ok, hlt, bne] <;>
    by_cases h1 : inst = 0#u16 <;> by_cases h2 : inst = 65535#u16 <;>
    by_cases h3 : svc = 65535#u16 <;> by_cases h4 : maj = 255#u8 <;>
    by_cases h5 : res < 32768#u16 <;> by_cases h6 : res = 65535#u16 <;>
    simp [h1, h2, h3, h4, h5, h6]

/-- `validate` accepts exactly the topics spec `validTopic` accepts, and the reason for a
refusal is a rule the topic really breaks. -/
theorem TopicCheckRequest_validate_spec (req : relay.TopicCheckRequest) (u : Uri)
    (ht : TopicMatches req.topic u) :
    ∃ res, relay.TopicCheckRequest.impl.validate req = ok res ∧
      match res with
      | .Ok _ => validTopic (absVersion req.version) u = true
      | .Err e => validTopic (absVersion req.version) u = false ∧
          TopicBroken (absVersion req.version) u e := by
  obtain ⟨res, b, hres, hb, hagree⟩ := TopicCheckRequest_validate_agrees req
  have hspec := TopicCheckRequest_is_valid_spec req u ht
  rw [hb] at hspec
  simp only [ok.injEq] at hspec
  refine ⟨res, hres, ?_⟩
  cases res with
  | Ok _ => rw [← hspec]; exact hagree
  | Err e =>
    refine ⟨by rw [← hspec]; exact hagree, ?_⟩
    clear hspec hagree hb
    obtain ⟨hauth, hsrv, hinst, hmaj, hrsc⟩ := ht
    unfold relay.TopicCheckRequest.impl.validate at hres
    rw [hauth, AuthorityClass_is_valid_host_spec, AuthorityClass_is_wildcard_spec,
      AuthorityClass_is_local_spec] at hres
    cases hv : req.version <;> simp only [hv, bind_ok] at hres <;>
      (repeat' split at hres) <;>
      simp only [ok.injEq, core.result.Result.Err.injEq, reduceCtorEq] at hres <;>
      subst hres <;> simp_all [TopicBroken, absVersion]

theorem TopicRelation_try_from_code_spec (v : relay.RelayVersion) (field : Option Std.U64) :
    ∃ out, relay.TopicRelation.impl.try_from_code v field = ok out ∧
      match out with
      | .Ok r => decode (absVersion v) (field.map (·.val)) = some (absRelation r)
      | .Err .Missing => decode (absVersion v) (field.map (·.val)) = none ∧ field = none ∧ v = .V4
      | .Err .Unknown => decode (absVersion v) (field.map (·.val)) = none ∧ field.isSome := by
  obtain ⟨out, hout, hdec⟩ := TopicRelation_from_code_spec v field
  unfold relay.TopicRelation.impl.try_from_code
  simp only [hout, bind_ok]
  cases out with
  | some r => exact ⟨_, rfl, hdec.symm⟩
  | none =>
    cases field with
    | some n => exact ⟨_, rfl, hdec.symm, rfl⟩
    | none =>
      refine ⟨_, rfl, hdec.symm, rfl, ?_⟩
      cases v
      · simp [relay.TopicRelation.impl.from_code] at hout
      · rfl

/-! ## Accessors -/

theorem SubscriptionRelay_version_spec (r : relay.SubscriptionRelay) :
    relay.SubscriptionRelay.impl.version r = ok r.relay_version := rfl

theorem SubscriptionRelay_kind_spec (r : relay.SubscriptionRelay) :
    relay.SubscriptionRelay.impl.kind r = ok r.command := rfl

theorem SubscriptionRelay_source_instance_spec (r : relay.SubscriptionRelay) :
    relay.SubscriptionRelay.impl.source_instance r = ok r.local_instance := rfl

theorem SubscriptionRelay_sink_instance_spec (r : relay.SubscriptionRelay) :
    relay.SubscriptionRelay.impl.sink_instance r = ok r.remote_instance := rfl

theorem SubscriptionRelay_topic_obs (r : relay.SubscriptionRelay) :
    relay.SubscriptionRelay.impl.topic r = ok r.topic := rfl

theorem SubscriptionRelay_major_version_spec (r : relay.SubscriptionRelay) :
    ∃ m, relay.SubscriptionRelay.impl.major_version r = ok m ∧
      m.val = (if absVersion r.relay_version == .v3 then (3 : UInt8) else 4).toNat := by
  cases h : r.relay_version
  · exact ⟨3#u8, by simp [relay.SubscriptionRelay.impl.major_version, relay.RelayVersion.impl.major, h], rfl⟩
  · exact ⟨4#u8, by simp [relay.SubscriptionRelay.impl.major_version, relay.RelayVersion.impl.major, h], rfl⟩

theorem SubscriptionRelay_sink_resource_spec (r : relay.SubscriptionRelay) :
    ∃ x, relay.SubscriptionRelay.impl.sink_resource r = ok x ∧
      x.val = (if absKind r.command == .start then (1 : UInt16) else 2).toNat := by
  cases h : r.command
  · exact ⟨1#u16, by simp [relay.SubscriptionRelay.impl.sink_resource, relay.RelayKind.impl.method_resource, h], rfl⟩
  · exact ⟨2#u16, by simp [relay.SubscriptionRelay.impl.sink_resource, relay.RelayKind.impl.method_resource, h], rfl⟩

theorem SubscriptionRelay_ttl_ms_spec (r : relay.SubscriptionRelay) :
    relay.SubscriptionRelay.impl.ttl_ms r = ok r.request_ttl_ms := rfl

theorem SubscriptionRelay_window_spec (r : relay.SubscriptionRelay) :
    relay.SubscriptionRelay.impl.window r = ok r.payload_window := rfl

/-- An Unsubscribe body is the topic alone, whatever options are supplied. -/
theorem fields_stop (v : Version) (u : Uri) (o o' : Options) :
    fields v u .stop o = fields v u .stop o' := by
  cases v <;> rfl

/-- The first payload field is the topic, for both commands and both generations. -/
theorem fields_head (v : Version) (u : Uri) (k : Kind) (o : Options) :
    (fields v u k o).head? = some (UPProtocol.Basics.Field.message 1 u.fields) := by
  cases v <;> cases k <;> rfl

/-! ## Relay construction -/

/-- The rule a `RelayError` names, stated on the spec `relay` arguments. An authority that is
"not a concrete host" is invalid, empty or the wildcard. -/
def RelayBroken (v : Version) (host : String) (src dst : Nat) (u : Uri) (k : Kind) (o : Options)
    (ttl : Nat) : relay.RelayError → Prop
  | .SourceAuthority => (validHost host && host != "" && host != "*") = false
  | .SourceInstance => src = 0 ∨ src = 65535
  | .SinkAuthority => (validHost u.host && u.host != "" && u.host != "*") = false
  | .SinkInstance => dst = 0 ∨ dst = 65535
  | .Topic e => TopicBroken v u e
  | .SharedInstance => host = u.host ∧ src = dst
  | .ZeroTtl => ttl = 0
  | .TtlTooLong => ttl > 4294967295
  | .ExpirationTooLate => o.validFor k = false

/-- `try_build` accepts exactly when every rule holds, and otherwise names a broken one. -/
private theorem try_build_cases (req : relay.RelayRequest) (host : String) (u : Uri)
    (hloc : req.local_authority = classify host)
    (htopic : TopicMatches req.topic u)
    (hshared : req.local_authority_key = req.topic.authority_key ↔ host = u.host) :
    let cond := (validHost host && host != "" && host != "*" && req.source_instance != 0#u16 &&
          req.source_instance != 65535#u16 &&
        (validHost u.host && u.host != "" && u.host != "*" && req.sink_instance != 0#u16 &&
          req.sink_instance != 65535#u16) &&
        validTopic (absVersion req.version) u &&
        (decide ¬(host == u.host) = true || req.source_instance != req.sink_instance) &&
        validTTL req.ttl_ms.val &&
        (absOptions req.window).validFor (absKind req.kind))
    (cond = true ∧ relay.SubscriptionRelay.impl.try_build req = ok (.Ok {
        relay_version := req.version, command := req.kind,
        local_instance := req.source_instance, remote_instance := req.sink_instance,
        topic := req.topic, request_ttl_ms := UScalar.cast .U32 req.ttl_ms,
        payload_window := match req.kind with
          | .Subscribe => req.window
          | .Unsubscribe => { expiry_ms := none, period_ms := none } })) ∨
    (∃ e, cond = false ∧ relay.SubscriptionRelay.impl.try_build req = ok (.Err e) ∧
      RelayBroken (absVersion req.version) host req.source_instance.val req.sink_instance.val u
        (absKind req.kind) (absOptions req.window) req.ttl_ms.val e) := by
  intro cond
  obtain ⟨res, hres, hval⟩ :=
    TopicCheckRequest_validate_spec { version := req.version, topic := req.topic } u htopic
  unfold relay.SubscriptionRelay.impl.try_build
  rw [hloc, htopic.authority, AuthorityClass_is_named_spec, AuthorityClass_is_named_spec, hres,
    is_valid_ttl_spec, RelayKind_admits_window_spec]
  simp only [bind_ok, relay.is_concrete_instance, hshared]
  cases h1 : (validHost host && host != "" && host != "*") with
  | false => exact .inr ⟨.SourceAuthority, by simp only [cond, h1, Bool.false_and], rfl, h1⟩
  | true =>
  cases h2 : (req.source_instance != 0#u16 && req.source_instance != 65535#u16) with
  | false =>
    refine .inr ⟨.SourceInstance, ?_, rfl, ?_⟩
    · simp only [cond, h1, Bool.true_and, h2, Bool.false_and]
    · simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h2
      rcases h2 with h | h <;> simp [RelayBroken, h]
  | true =>
  cases h3 : (validHost u.host && u.host != "" && u.host != "*") with
  | false =>
    exact .inr ⟨.SinkAuthority, by simp only [cond, h1, h2, h3, Bool.true_and, Bool.false_and], rfl, h3⟩
  | true =>
  cases h4 : (req.sink_instance != 0#u16 && req.sink_instance != 65535#u16) with
  | false =>
    refine .inr ⟨.SinkInstance, ?_, rfl, ?_⟩
    · simp only [cond, h1, h2, h3, h4, Bool.true_and, Bool.false_and]
    · simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h4
      rcases h4 with h | h <;> simp [RelayBroken, h]
  | true =>
  cases res with
  | Err e =>
    exact .inr ⟨.Topic e, by simp only [cond, h1, h2, h3, h4, hval.1, Bool.true_and, Bool.false_and],
      rfl, hval.2⟩
  | Ok _ =>
  have h5 : validTopic (absVersion req.version) u = true := hval
  by_cases h6 : host = u.host ∧ req.source_instance = req.sink_instance
  · refine .inr ⟨.SharedInstance, ?_, ?_, h6.1, congrArg (·.val) h6.2⟩
    · simp [cond, h6.1, h6.2]
    · simp [h6.1, h6.2]
  · have h6' : (decide (host = u.host) && decide (req.source_instance = req.sink_instance)) = false := by
      by_cases ha : host = u.host <;> by_cases hb : req.source_instance = req.sink_instance <;>
        simp_all
    have h6'' : (decide ¬(host == u.host) = true || req.source_instance != req.sink_instance) = true := by
      by_cases ha : host = u.host <;> by_cases hb : req.source_instance = req.sink_instance <;>
        simp_all
    simp only [h6', Bool.false_eq_true, ↓reduceIte]
    by_cases h7 : req.ttl_ms = 0#u64
    · refine .inr ⟨.ZeroTtl, ?_, by simp [h7], by simp [RelayBroken, h7]⟩
      simp [cond, h7, validTTL]
    · have h7' : req.ttl_ms.val ≠ 0 := fun h => h7 (by scalar_tac)
      simp only [h7, ↓reduceIte]
      cases h8 : validTTL req.ttl_ms.val with
      | false =>
        refine .inr ⟨.TtlTooLong, by simp only [cond, h8, Bool.and_false, Bool.false_and], rfl, ?_⟩
        simp only [validTTL, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h8
        simp only [RelayBroken]; omega
      | true =>
      cases h9 : (absOptions req.window).validFor (absKind req.kind) with
      | false => exact .inr ⟨.ExpirationTooLate, by simp only [cond, h9, Bool.and_false], rfl, h9⟩
      | true =>
        refine .inl ⟨?_, ?_⟩
        · simp only [cond, h1, h2, h3, h4, h5, h6'', h8, h9, Bool.and_self, Bool.true_and]
        · cases hk : req.kind <;> simp [lift, expiry.ExpiryWindow.impl.unbounded]

/-- `try_build` refines spec `relay` for any local host `host` and topic `u` that the request
describes, with `hostOf` the shell's injective table of authority names. No premise relates the
two endpoints: the function compares the keys itself. Both sides refuse together, and the reason
is a rule the request really breaks. On success every endpoint field and the TTL agree, and the
returned relay alone determines the spec body. Its topic names `u`, field 1 is
`.message 1 (absTopic hostOf r.topic).fields`, and `sr.body` is exactly
`fields v (absTopic hostOf r.topic) k (absOptions r.payload_window)`. -/
theorem SubscriptionRelay_try_build_spec (hostOf : Std.U64 → String)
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
      | _, _ => False := by
  intro srcU16 dstU16 v k major
  have hsrcLt : req.source_instance.val < 65536 := by scalar_tac
  have hdstLt : req.sink_instance.val < 65536 := by scalar_tac
  have hsrcVal : srcU16.toNat = req.source_instance.val := by
    simp [srcU16, Nat.mod_eq_of_lt hsrcLt]
  have hdstVal : dstU16.toNat = req.sink_instance.val := by
    simp [dstU16, Nat.mod_eq_of_lt hdstLt]
  have hsrc0 : (req.source_instance != 0#u16) = (srcU16 != 0) :=
    u16_bne_eq _ 0#u16 srcU16 0 hsrcVal.symm (by decide)
  have hsrcW : (req.source_instance != 65535#u16) = (srcU16 != 65535) :=
    u16_bne_eq _ 65535#u16 srcU16 65535 hsrcVal.symm (by decide)
  have hdst0 : (req.sink_instance != 0#u16) = (dstU16 != 0) :=
    u16_bne_eq _ 0#u16 dstU16 0 hdstVal.symm (by decide)
  have hdstW : (req.sink_instance != 65535#u16) = (dstU16 != 65535) :=
    u16_bne_eq _ 65535#u16 dstU16 65535 hdstVal.symm (by decide)
  have hsd : (req.source_instance != req.sink_instance) = (srcU16 != dstU16) :=
    u16_bne_eq _ _ srcU16 dstU16 hsrcVal.symm hdstVal.symm
  have hshared : req.local_authority_key = req.topic.authority_key ↔ host = u.host := by
    rw [← hhost, ← hpeer]; exact hinj.eq_iff.symm
  have habs : absTopic hostOf req.topic = u := absTopic_eq hpeer htopic
  have hcases := try_build_cases req host u hloc htopic hshared
  unfold Subscription.relay
  have hsrcSide :
      ((validHost host && host != "" && host != "*") && (req.source_instance != 0#u16) &&
        (req.source_instance != 65535#u16)) =
      ((Uri.mk host 0 srcU16 major 0).reply && (host != "")) := by
    rw [hsrc0, hsrcW]
    simp only [Uri.reply, Uri.concrete, Uri.valid]
    have hmaj : (major != 255) = true := by simp only [major]; cases v <;> decide
    have h0 : ((0 : UInt16) != 65535) = true := by decide
    have h00 : ((0 : UInt16) == 0) = true := by decide
    rw [hmaj, h0, h00]
    simp only [Bool.and_true, bne]
    generalize validHost host = a
    generalize (host == "") = b
    generalize (host == "*") = c
    generalize (srcU16 == 0) = d
    generalize (srcU16 == 65535) = e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  have hdstSide :
      ((validHost u.host && u.host != "" && u.host != "*") && (req.sink_instance != 0#u16) &&
        (req.sink_instance != 65535#u16)) =
      ((Uri.mk u.host 0 dstU16 major (if k == .start then 1 else 2)).method && (u.host != "")) := by
    rw [hdst0, hdstW]
    simp only [Uri.method, Uri.concrete, Uri.valid]
    have hmaj : (major != 255) = true := by simp only [major]; cases v <;> decide
    have hres1 : decide ((if k == .start then (1 : UInt16) else 2) > 0) = true := by
      cases (k == Kind.start) <;> decide
    have hres2 : decide ((if k == .start then (1 : UInt16) else 2) < 32768) = true := by
      cases (k == Kind.start) <;> decide
    have hres3 : ((if k == .start then (1 : UInt16) else 2) != 65535) = true := by
      cases (k == Kind.start) <;> decide
    have h0 : ((0 : UInt16) != 65535) = true := by decide
    rw [hmaj, hres1, hres2, hres3, h0]
    simp only [Bool.and_true, bne]
    generalize validHost u.host = a
    generalize (u.host == "") = b
    generalize (u.host == "*") = c
    generalize (dstU16 == 0) = d
    generalize (dstU16 == 65535) = e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  have hcond :
      (validHost host && host != "" && host != "*" && req.source_instance != 0#u16 &&
          req.source_instance != 65535#u16 &&
        (validHost u.host && u.host != "" && u.host != "*" && req.sink_instance != 0#u16 &&
          req.sink_instance != 65535#u16) &&
        validTopic (absVersion req.version) u &&
        (decide ¬(host == u.host) = true || req.source_instance != req.sink_instance) &&
        validTTL req.ttl_ms.val &&
        (absOptions req.window).validFor (absKind req.kind)) =
      ((Uri.mk host 0 srcU16 major 0).reply &&
        (Uri.mk u.host 0 dstU16 major (if k == .start then 1 else 2)).method &&
        validTopic v u && host != "" && u.host != "" &&
        (host != u.host || srcU16 != dstU16) && validTTL req.ttl_ms.val &&
        (absOptions req.window).validFor k) := by
    rw [hsrcSide, hdstSide, hsd]
    have hnh : decide (¬ (host == u.host) = true) = (host != u.host) := by
      simp only [bne]
      cases (host == u.host) <;> decide
    rw [hnh]
    generalize (Uri.mk host 0 srcU16 major 0).reply = a
    generalize (host != "") = b
    generalize (Uri.mk u.host 0 dstU16 major (if k == .start then 1 else 2)).method = c
    generalize (u.host != "") = d
    generalize validTopic v u = e
    generalize (host != u.host || srcU16 != dstU16) = f
    generalize validTTL req.ttl_ms.val = g
    generalize (absOptions req.window).validFor k = h
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      cases g <;> cases h <;> rfl
  simp only [hcond] at hcases
  rcases hcases with ⟨hok, heq⟩ | ⟨e, hok, heq, hbroken⟩
  · have httlLe : req.ttl_ms.val ≤ 4294967295 := by
      have : validTTL req.ttl_ms.val = true := by simp_all
      unfold validTTL at this; simp_all
    have hcastTtl : (UScalar.cast .U32 req.ttl_ms).val = req.ttl_ms.val := by
      rw [UScalar.cast_val_eq]
      have : req.ttl_ms.val < 2 ^ UScalarTy.U32.numBits := by simp [UScalarTy.numBits]; omega
      exact Nat.mod_eq_of_lt this
    refine ⟨_, heq, ?_⟩
    simp only [major] at hok
    simp only [hok, ↓reduceIte, true_and]
    refine ⟨rfl, rfl, hsrcVal.symm, hdstVal.symm, hcastTtl, habs, ?_, ?_⟩
    · rw [habs]; exact fields_head _ _ _ _
    rw [habs]
    cases hk : req.kind
    · simp [k, absKind, hk]
    · simp only [k, absKind, hk]
      exact fields_stop _ _ _ _
  · refine ⟨_, heq, ?_⟩
    simp only [major] at hok
    simp only [hok, Bool.false_eq_true, ↓reduceIte]
    exact hbroken

/-- `build` is `try_build` without the reason. -/
theorem SubscriptionRelay_build_eq (req : relay.RelayRequest) :
    relay.SubscriptionRelay.impl.build req = (do
      let r ← relay.SubscriptionRelay.impl.try_build req
      match r with
      | .Ok relay => ok (some relay)
      | .Err _ => ok none) := rfl

/-- `build` refines spec `relay` exactly as `try_build` does, and refuses with `None`. -/
theorem SubscriptionRelay_build_spec (hostOf : Std.U64 → String)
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
      | _, _ => False := by
  intro srcU16 dstU16 v k major
  obtain ⟨out, hout, h⟩ := SubscriptionRelay_try_build_spec hostOf hinj req host u hhost hpeer hloc htopic
  rw [SubscriptionRelay_build_eq, hout]
  simp only [srcU16, dstU16, v, k, major, bind_ok]
  cases hs : Subscription.relay (absVersion req.version) host (UInt16.ofNat req.source_instance.val)
      (UInt16.ofNat req.sink_instance.val) u (absKind req.kind) (absOptions req.window)
      req.ttl_ms.val <;> cases out <;> simp only [hs] at h
  · exact ⟨_, rfl, trivial⟩
  · exact ⟨_, rfl, h⟩

private theorem is_named_eq (c : relay.AuthorityClass) :
    relay.AuthorityClass.impl.is_named c = ok (c == .Named) := by cases c <;> rfl

/-- An accepted relay keeps the topic of its request, with no assumption on the request. -/
theorem SubscriptionRelay_try_build_topic (req : relay.RelayRequest) (r : relay.SubscriptionRelay)
    (h : relay.SubscriptionRelay.impl.try_build req = ok (.Ok r)) : r.topic = req.topic := by
  obtain ⟨res, _, hres, _⟩ := TopicCheckRequest_validate_agrees
    { version := req.version, topic := req.topic }
  unfold relay.SubscriptionRelay.impl.try_build at h
  simp only [is_named_eq, hres, is_valid_ttl_spec, RelayKind_admits_window_spec, bind_ok,
    relay.is_concrete_instance, lift, expiry.ExpiryWindow.impl.unbounded] at h
  (repeat' split at h) <;> simp only [ok.injEq, core.result.Result.Ok.injEq, reduceCtorEq] at h <;>
    subst h <;> rfl

/-- One instance of one authority is never both endpoints. The keys and instances are the only
facts used: nothing else the caller supplies can turn the refusal off. -/
theorem SubscriptionRelay_try_build_never_loops (req : relay.RelayRequest)
    (hkey : req.local_authority_key = req.topic.authority_key)
    (hinst : req.source_instance = req.sink_instance) (r : relay.SubscriptionRelay) :
    relay.SubscriptionRelay.impl.try_build req ≠ ok (.Ok r) := by
  intro h
  obtain ⟨res, _, hres, _⟩ := TopicCheckRequest_validate_agrees
    { version := req.version, topic := req.topic }
  unfold relay.SubscriptionRelay.impl.try_build at h
  simp only [is_named_eq, hres, bind_ok, relay.is_concrete_instance, hkey, hinst, decide_true,
    Bool.and_self, ↓reduceIte] at h
  (repeat' split at h) <;> simp only [ok.injEq, reduceCtorEq] at h

/-- `topic` of an accepted relay is what field 1 of the spec payload encodes. -/
theorem SubscriptionRelay_topic_spec (hostOf : Std.U64 → String)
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
      sr.body.head? = some (UPProtocol.Basics.Field.message 1 (absTopic hostOf t).fields) := by
  obtain ⟨out, hout, h⟩ :=
    SubscriptionRelay_try_build_spec hostOf hinj req host u hhost hpeer hloc htopic
  rw [hr] at hout
  simp only [ok.injEq] at hout
  subst hout
  cases hs : Subscription.relay (absVersion req.version) host (UInt16.ofNat req.source_instance.val)
      (UInt16.ofNat req.sink_instance.val) u (absKind req.kind) (absOptions req.window)
      req.ttl_ms.val with
  | none => simp only [hs] at h
  | some sr =>
    simp only [hs] at h
    obtain ⟨_, _, _, _, _, _, _, habs, hhead, _⟩ := h
    exact ⟨_, sr, rfl, rfl, SubscriptionRelay_try_build_topic req r hr, habs, hhead⟩

end UpSubscriptionCore
