-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Execution.Subscription
import UPProtocol.Spec.Execution.SubscriptionWire

/-!
# Executable Lean 4 DRT Oracle (`up-subscription-drt`)

Standalone `lake exe` target outside `UpSubscriptionCoreAllProofs` (zero `IO` in proof modules).
Reads deterministic test vectors on stdin and emits one verdict line per vector computed directly
from live `UPProtocol.Spec.Execution.Subscription` and `UPProtocol.Spec.Execution.SubscriptionWire`
(`up-spec-lean4` `v0.12.1`).
-/

open UPProtocol UPProtocol.Execution UPProtocol.Execution.Subscription

namespace UpSubscriptionDrt

private def u64Max : Nat := 18446744073709551615

private def bStr (b : Bool) : String := if b then "1" else "0"

private def optNatStr : Option Nat → String
  | none => "-"
  | some n => toString n

private def optU32Str : Option UInt32 → String
  | none => "-"
  | some n => toString n.toNat

private def optStr : Option String → String
  | none => "-"
  | some s => s

private def parseNat (tok : String) : Except String Nat :=
  match tok.toNat? with
  | some n => .ok n
  | none => .error s!"invalid nat: {tok}"

private def parseBool (tok : String) : Except String Bool :=
  match tok with
  | "0" => .ok false
  | "1" => .ok true
  | _ => .error s!"invalid bool: {tok}"

private def parseOptNat (tok : String) : Except String (Option Nat) :=
  if tok == "-" then .ok none else (parseNat tok).map some

private def parseOptU32 (tok : String) : Except String (Option UInt32) :=
  if tok == "-" then .ok none
  else do
    let n ← parseNat tok
    if n > 4294967295 then throw s!"u32 overflow: {n}"
    return some (UInt32.ofNat n)

private def parseVersion (tok : String) : Except String Version :=
  match tok with
  | "0" => .ok .v3
  | "1" => .ok .v4
  | _ => .error s!"invalid version: {tok}"

private def parseRelation (tok : String) : Except String Relation :=
  match tok with
  | "0" => .ok .off
  | "1" => .ok .pending
  | "2" => .ok .active
  | _ => .error s!"invalid relation: {tok}"

private def parseKind (tok : String) : Except String Kind :=
  match tok with
  | "0" => .ok .start
  | "1" => .ok .stop
  | _ => .error s!"invalid kind: {tok}"

private def parsePhase (tok : String) : Except String Phase :=
  match tok with
  | "0" => .ok .live
  | "1" => .ok .timedOut
  | "2" => .ok .queued
  | "3" => .ok .superseded
  | _ => .error s!"invalid phase: {tok}"

private def relStr : Relation → String
  | .off => "off"
  | .pending => "pending"
  | .active => "active"

private def phaseStr : Phase → String
  | .live => "live"
  | .timedOut => "timed_out"
  | .queued => "queued"
  | .superseded => "superseded"

private def kindStr : Kind → String
  | .start => "start"
  | .stop => "stop"

private def hostFromCode (code : Nat) : String :=
  match code with
  | 0 => ""
  | 1 => "*"
  | 2 => "bad/host"
  | n => s!"h{n}"

private def mkPolicy (v : Version) (remoteCfg indef : Bool)
    (v3Timeout : Nat := 300000) (rpcTimeout : Option Nat := none) : Policy :=
  { version := v
    host := "a"
    topic := ⟨if remoteCfg then "b" else "a", 1, 1, 1, 32768⟩
    sameNetwork := true
    sameImplementation := true
    localInstance := 1
    peerInstance := 1
    indefinite := indef
    v3Timeout := v3Timeout
    rpcTimeout := rpcTimeout }

/-- Injective caller URI mapping for DRT keys `1..=65534`:
even keys live on the topic's host (`remoteForwarding = false`),
odd keys live on a distinct host `"c<k>"` (`remoteForwarding = true`). -/
private def uriOfKey (remoteCfg : Bool) (k : Nat) : Uri :=
  if k % 2 == 0 then
    ⟨if remoteCfg then "b" else "a", UInt16.ofNat k, 1, 1, 0⟩
  else
    ⟨s!"c{k}", 1, 1, 1, 0⟩

private def keyOfUri (u : Uri) : Nat :=
  if u.host.startsWith "c" then
    (u.host.drop 1).toString.toNat?.getD 0
  else
    u.service.toNat

private def fmtOpts (o : Options) : String :=
  s!"{optNatStr o.expiry}/{optU32Str o.period}"

/-! ## Category 1: `expiry` -/

private def evalExpiry (tokens : Array String) : Except String String := do
  if tokens.size != 9 then throw s!"expiry: expected 9 tokens, got {tokens.size}"
  let id := tokens[1]!
  let e1 ← parseOptNat tokens[2]!
  let p1 ← parseOptU32 tokens[3]!
  let e2 ← parseOptNat tokens[4]!
  let p2 ← parseOptU32 tokens[5]!
  let now ← parseNat tokens[6]!
  let kind ← parseKind tokens[7]!
  let ttl ← parseNat tokens[8]!
  let o1 : Options := { expiry := e1, period := p1 }
  let o2 : Options := { expiry := e2, period := p2 }
  let dummyHolder : Holder := { client := 0, uri := ⟨"c1", 1, 1, 1, 0⟩, options := o2 }
  let a1 := alive now o1
  let a2 := alive now o2
  let c12 := covers o1 o2
  let c21 := covers o2 o1
  let merged := mergeOptions o1 dummyHolder
  let adm := o1.validFor kind
  let ttlOk := validTTL ttl
  let empty : State := {}
  return s!"expiry {id} {bStr a1} {bStr a2} {bStr c12} {bStr c21} {fmtOpts merged} {bStr adm} {bStr ttlOk} {bStr empty.unresolved} {empty.pendingStops.length} {bStr empty.lastStopConfirmed}"

/-! ## Category 2: `code` -/

private def evalCode (tokens : Array String) : Except String String := do
  if tokens.size != 6 then throw s!"code: expected 6 tokens, got {tokens.size}"
  let id := tokens[1]!
  let ver ← parseVersion tokens[2]!
  let rel ← parseRelation tokens[3]!
  let kind ← parseKind tokens[4]!
  let rawCode ← parseOptNat tokens[5]!
  let major : Nat := if ver == .v3 then 3 else 4
  let mres : Nat := if kind == .start then 1 else 2
  let t := tag ver rel
  let dec := decode ver rawCode
  let decStr := match dec with
    | none => "none"
    | some r => relStr r
  let tryStr := match dec with
    | some r => s!"ok:{relStr r}"
    | none =>
      match rawCode with
      | none => "err:missing"
      | some _ => "err:unknown"
  return s!"code {id} {major} {mres} {t} {decStr} {tryStr}"

/-! ## Category 3: `relay` -/

private def evalRelay (tokens : Array String) : Except String String := do
  if tokens.size != 15 then throw s!"relay: expected 15 tokens, got {tokens.size}"
  let id := tokens[1]!
  let ver ← parseVersion tokens[2]!
  let kind ← parseKind tokens[3]!
  let locCode ← parseNat tokens[4]!
  let srcInst ← parseNat tokens[5]!
  let dstInst ← parseNat tokens[6]!
  let topCode ← parseNat tokens[7]!
  let svc ← parseNat tokens[8]!
  let tinst ← parseNat tokens[9]!
  let maj ← parseNat tokens[10]!
  let res ← parseNat tokens[11]!
  let exp ← parseOptNat tokens[12]!
  let per ← parseOptU32 tokens[13]!
  let ttl ← parseNat tokens[14]!
  let locHost := hostFromCode locCode
  let topHost := hostFromCode topCode
  let u : Uri := ⟨topHost, UInt16.ofNat svc, UInt16.ofNat tinst, UInt8.ofNat maj, UInt16.ofNat res⟩
  let opts : Options := { expiry := exp, period := per }
  let vh := validHost locHost
  let isLoc := locHost == ""
  let isWild := locHost == "*"
  let isNamed := vh && !isLoc && !isWild
  let topicOk := validTopic ver u
  let relRes := Subscription.relay ver locHost (UInt16.ofNat srcInst) (UInt16.ofNat dstInst) u kind opts ttl
  let relVerdict := match relRes with
    | none => "none"
    | some sr =>
      let payOpts : Options := match kind with | .start => opts | .stop => {}
      let headOk := sr.body.head? == some (UPProtocol.Basics.Field.message 1 u.fields)
      let bodyOk := sr.body == fields ver u kind payOpts
      let major : Nat := if ver == Version.v3 then 3 else 4
      s!"ok:{major}:{kindStr kind}:{sr.source.instanceId.toNat}:{sr.sink.instanceId.toNat}:{sr.sink.resource.toNat}:{sr.ttl}:{u.service.toNat}:{u.instanceId.toNat}:{u.major.toNat}:{u.resource.toNat}:{fmtOpts payOpts}:{bStr (headOk && bodyOk)}"
  return s!"relay {id} {bStr vh} {bStr isLoc} {bStr isWild} {bStr isNamed} {bStr topicOk} {relVerdict}"

/-! ## Category 4: `sample` -/

private def evalSample (tokens : Array String) : Except String String := do
  if tokens.size != 11 then throw s!"sample: expected 11 tokens, got {tokens.size}"
  let id := tokens[1]!
  let ver ← parseVersion tokens[2]!
  let sameNet ← parseBool tokens[3]!
  let sameImpl ← parseBool tokens[4]!
  let callerSameHost ← parseBool tokens[5]!
  let status ← parseRelation tokens[6]!
  let exp ← parseOptNat tokens[7]!
  let per ← parseOptU32 tokens[8]!
  let last ← parseOptNat tokens[9]!
  let now ← parseNat tokens[10]!
  let p : Policy :=
    { version := ver
      host := "a"
      topic := ⟨"b", 1, 1, 1, 32768⟩
      sameNetwork := sameNet
      sameImplementation := sameImpl }
  let callerUri : Uri := ⟨if callerSameHost then "b" else "c", 1, 1, 1, 0⟩
  let rf := p.remoteForwarding callerUri
  let h : Holder :=
    { client := 7
      uri := callerUri
      status := status
      options := { expiry := exp, period := per }
      last := last }
  let s : State := { now := now, holders := [h] }
  let s' := sample p s
  let due := s'.log == [Output.sampled 7]
  let newLast := (s'.holders.head?.bind Holder.last)
  return s!"sample {id} {bStr rf} {bStr due} {optNatStr newLast}"

/-! ## Category 5: `holders` -/

private def parseHolderTokens (remoteCfg : Bool) (tokens : Array String) (off : Nat) :
    Except String Holder := do
  let k ← parseNat tokens[off]!
  let cid ← parseNat tokens[off + 1]!
  let st ← parseRelation tokens[off + 2]!
  let exp ← parseOptNat tokens[off + 3]!
  let per ← parseOptU32 tokens[off + 4]!
  let last ← parseOptNat tokens[off + 5]!
  return {
    client := cid
    uri := uriOfKey remoteCfg k
    status := st
    options := { expiry := exp, period := per }
    last := last
  }

private def fmtHolders (hs : List Holder) : String :=
  if hs.isEmpty then "-"
  else String.intercalate "," (hs.map fun h => s!"{keyOfUri h.uri}:{relStr h.status}")

private def evalHolders (tokens : Array String) : Except String String := do
  if tokens.size < 13 then throw s!"holders: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let ver ← parseVersion tokens[2]!
  let remoteCfg ← parseBool tokens[3]!
  let indef ← parseBool tokens[4]!
  let now ← parseNat tokens[5]!
  let shExp ← parseOptNat tokens[6]!
  let shPer ← parseOptU32 tokens[7]!
  let queryKey ← parseNat tokens[8]!
  let removeKey ← parseNat tokens[9]!
  let setRel ← parseRelation tokens[10]!
  let cap ← parseNat tokens[11]!
  let nRows ← parseNat tokens[12]!
  if tokens.size != 13 + 6 * nRows then
    throw s!"holders {id}: expected {13 + 6 * nRows} tokens, got {tokens.size}"
  let p := mkPolicy ver remoteCfg indef
  let mut rows : List Holder := []
  let mut upsertMarks : List String := []
  for idx in [:nRows] do
    let h ← parseHolderTokens remoteCfg tokens (13 + 6 * idx)
    let others := rows.filter (·.uri != h.uri)
    if others.length < cap then
      rows := h :: others
      upsertMarks := upsertMarks ++ ["1"]
    else
      upsertMarks := upsertMarks ++ ["0"]
  let s : State := { now := now, holders := rows }
  let qUri := uriOfKey remoteCfg queryKey
  let rUri := uriOfKey remoteCfg removeKey
  let len := s.holders.length
  let empty := s.holders.isEmpty
  let qStatus := s.readUri p qUri
  let hasPeer := !(s.demand p).isEmpty
  let hasAlive := !(s.holders.filter (alive now ·.options)).isEmpty
  let agg := aggregate p (s.demand p)
  let shared : Options := { expiry := shExp, period := shPer }
  let cov := alive now shared && (s.demand p).all fun h => covers shared h.options
  let removed := s.holders.find? (·.uri == rUri)
  let afterRem : State := { s with holders := s.holders.filter (·.uri != rUri) }
  let afterSet := setAll p afterRem setRel
  let afterExp := ageAll p afterSet now
  let upStr := if upsertMarks.isEmpty then "-" else String.intercalate "" upsertMarks
  let remKeyStr := optNatStr (removed.map fun h => keyOfUri h.uri)
  return s!"holders {id} {upStr} {len} {bStr empty} {relStr qStatus} {bStr hasPeer} {bStr hasAlive} {fmtOpts agg} {bStr cov} {remKeyStr} {afterRem.holders.length} {fmtHolders afterSet.holders} {fmtHolders afterExp.holders}"

/-! ## Category 6: `state` -/

private def parseCallOpt (tokens : Array String) (off : Nat) : Except String (Option Call) := do
  let present ← parseBool tokens[off]!
  let cid ← parseNat tokens[off + 1]!
  let ep ← parseNat tokens[off + 2]!
  let kind ← parseKind tokens[off + 3]!
  let due ← parseNat tokens[off + 4]!
  let exp ← parseOptNat tokens[off + 5]!
  let per ← parseOptU32 tokens[off + 6]!
  let phase ← parsePhase tokens[off + 7]!
  let seq ← parseNat tokens[off + 8]!
  let rpcDue ← parseNat tokens[off + 9]!
  if !present then return none
  return some {
    id := cid
    episode := ep
    kind := kind
    due := due
    options := { expiry := exp, period := per }
    phase := phase
    seq := seq
    rpcDue := rpcDue
  }

private def fmtCallSlot (calls : List Call) (k : Kind) : String :=
  match calls.find? (·.kind == k) with
  | none => "-"
  | some c => s!"{c.id}:{phaseStr c.phase}:{c.due}:{c.rpcDue}"

private def evalState (tokens : Array String) : Except String String := do
  if tokens.size < 58 then throw s!"state: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let ver ← parseVersion tokens[2]!
  let remoteCfg ← parseBool tokens[3]!
  let indef ← parseBool tokens[4]!
  let now ← parseNat tokens[5]!
  let episode ← parseNat tokens[6]!
  let nextId ← parseNat tokens[7]!
  let seq ← parseNat tokens[8]!
  let peerSeq ← parseOptNat tokens[9]!
  let remoteStatus ← parseRelation tokens[10]!
  let estPresent ← parseBool tokens[11]!
  let estExp ← parseOptNat tokens[12]!
  let estPer ← parseOptU32 tokens[13]!
  let promExp ← parseOptNat tokens[14]!
  let promPer ← parseOptU32 tokens[15]!
  let unresolved ← parseBool tokens[16]!
  let pendCount ← parseNat tokens[17]!
  let latestConf ← parseBool tokens[18]!
  let nextCmd ← parseNat tokens[19]!
  let failed ← parseBool tokens[20]!
  let remPend ← parseBool tokens[21]!
  let startOpt ← parseCallOpt tokens 22
  let stopOpt ← parseCallOpt tokens 32
  let leaseAlive ← parseBool tokens[42]!
  let leaveKeyNum ← parseNat tokens[43]!
  let timeoutMs ← parseNat tokens[44]!
  let rpcDlMs ← parseNat tokens[45]!
  let planKind ← parseKind tokens[46]!
  let planExp ← parseOptNat tokens[47]!
  let planPer ← parseOptU32 tokens[48]!
  let timerId ← parseNat tokens[49]!
  let queueId ← parseNat tokens[50]!
  let fanRel ← parseRelation tokens[51]!
  let fanExp ← parseOptNat tokens[52]!
  let fanPer ← parseOptU32 tokens[53]!
  let tickTarget ← parseNat tokens[54]!
  let resetCaller ← parseNat tokens[55]!
  let nHolders ← parseNat tokens[56]!
  let nInc ← parseNat tokens[57]!
  let expectedLen := 58 + 6 * nHolders + 6 * nInc
  if tokens.size != expectedLen then
    throw s!"state {id}: expected {expectedLen} tokens, got {tokens.size}"

  let mut holdersList : List Holder := []
  for idx in [:nHolders] do
    let h ← parseHolderTokens remoteCfg tokens (58 + 6 * idx)
    holdersList := holdersList ++ [h]
  let mut incList : List Holder := []
  for idx in [:nInc] do
    let h ← parseHolderTokens remoteCfg tokens (58 + 6 * nHolders + 6 * idx)
    incList := incList ++ [h]

  let p := mkPolicy ver remoteCfg indef timeoutMs (some rpcDlMs)
  if p.timeout != timeoutMs then
    throw s!"state {id}: policy timeout mismatch ({p.timeout} != {timeoutMs})"
  let est : Option Options := if estPresent then some { expiry := estExp, period := estPer } else none
  let prom : Options := { expiry := promExp, period := promPer }
  let calls : List Call := startOpt.toList ++ stopOpt.toList
  let pendingStops := List.range pendCount
  let latestStopCmd : Option Nat := if latestConf then some 99 else none
  let settledStops : List Nat := if latestConf then [99] else []
  let effTick := max tickTarget now
  let leases : List Lease :=
    if leaseAlive then [⟨0, { expiry := some effTick }, none⟩] else []

  let s : State := {
    now := now
    holders := holdersList
    remoteStatus := remoteStatus
    established := est
    leases := leases
    promised := prom
    episode := episode
    next := nextId
    calls := calls
    pendingStops := pendingStops
    settledStops := settledStops
    latestStopCmd := latestStopCmd
    nextCmd := nextCmd
    unresolved := unresolved
    failed := failed
    remotePending := remPend
    seq := seq
    peerSeq := peerSeq
  }

  let liveId := optNatStr ((currentStart s).map Call.id)
  let debt := s.debt
  let incDemand := incList.filter fun h => p.usesPeer h.uri
  let needs := needsStart p s incDemand
  let reqStart := optStr (startOpt.map fun c => bStr (required p s c))
  let reqStop := optStr (stopOpt.map fun c => bStr (required p s c))
  let supStart := optStr (startOpt.map fun c => phaseStr (Subscription.supersede c).phase)
  let supStop := optStr (stopOpt.map fun c => phaseStr (Subscription.supersede c).phase)

  let planOpts : Options := { expiry := planExp, period := planPer }
  let planStr :=
    if now + timeoutMs > u64Max || now + rpcDlMs > u64Max then "none"
    else
      let c := newCall p s planKind planOpts
      s!"ok:{c.id}:{c.episode}:{kindStr c.kind}:{c.due}:{c.rpcDue}:{c.seq}:{phaseStr c.phase}"

  let pLeave := mkPolicy ver remoteCfg indef
  let leaveUri := uriOfKey remoteCfg leaveKeyNum
  let afterLeave := leaveKey pLeave s (some leaveUri)
  let leaveStopDue := afterLeave.next != s.next
  let expStopDue := expiryStopDue p s effTick

  -- Live transition sequence: timer -> queue -> fanout -> ageAll -> reset.
  let s1 := step p s (.timer timerId)
  let s2 := step p s1 (.queue queueId)
  let fanOpts : Options := { expiry := fanExp, period := fanPer }
  let s3 := fanout p s2 fanRel fanOpts 0
  let s4 := ageAll p s3 effTick

  let resetStr :=
    if resetCaller != 0 then
      let sr := step p s4 (.reset (UInt16.ofNat resetCaller))
      s!"perm:{sr.episode}:{sr.holders.length}:{relStr sr.remoteStatus}:{sr.next}:{sr.seq}"
    else if s4.episode == u64Max then
      s!"exhausted:{s4.episode}:{s4.holders.length}:{relStr s4.remoteStatus}:{s4.next}:{s4.seq}"
    else
      let sr := step p s4 (.reset 0)
      s!"ok:{sr.episode}:{sr.holders.length}:{relStr sr.remoteStatus}:{sr.next}:{sr.seq}"

  let s3Est := match s3.established with | none => "-" | some o => fmtOpts o
  let s4Est := match s4.established with | none => "-" | some o => fmtOpts o

  return s!"state {id} {liveId} {bStr debt} {bStr needs} {reqStart} {reqStop} {supStart} {supStop} {planStr} {bStr leaveStopDue} {bStr expStopDue} {fmtCallSlot s1.calls .start} {fmtCallSlot s1.calls .stop} {fmtCallSlot s2.calls .start} {fmtCallSlot s2.calls .stop} {relStr s3.remoteStatus} {s3Est} {bStr s3.failed} {bStr s3.remotePending} {fmtHolders s3.holders} {s4.now} {fmtHolders s4.holders} {fmtCallSlot s4.calls .start} {fmtCallSlot s4.calls .stop} {bStr s4.unresolved} {s4Est} {relStr s4.remoteStatus} {resetStr}"

private def evalLine (line : String) : Except String String := do
  let tokens := (line.splitOn " ").filter (!·.isEmpty) |>.toArray
  if tokens.isEmpty then throw "empty line"
  match tokens[0]! with
  | "expiry" => evalExpiry tokens
  | "code" => evalCode tokens
  | "relay" => evalRelay tokens
  | "sample" => evalSample tokens
  | "holders" => evalHolders tokens
  | "state" => evalState tokens
  | tag => throw s!"unknown vector kind: {tag}"

end UpSubscriptionDrt

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  let mut lineNo : Nat := 0
  for raw in input.splitOn "\n" do
    lineNo := lineNo + 1
    let trimmed := raw.trimAscii.toString
    if !trimmed.isEmpty then
      match UpSubscriptionDrt.evalLine trimmed with
      | .ok out => IO.println out
      | .error msg =>
        IO.eprintln s!"DRT_ORACLE_ERROR line {lineNo}: {msg}"
        return 1
  return 0
