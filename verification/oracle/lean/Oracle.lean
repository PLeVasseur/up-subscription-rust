-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Execution.Subscription

/-!
# G10 oracle: the pinned uSubscription specification on the harness corpus

Imports only the pinned `UPProtocol.Spec.Execution.Subscription` module (and its pinned
closure); no extracted model, proof module or Aeneas library is linked. Each stdin line is one
harness vector `<case-id>\t<op>\t<arg>...`; each stdout line is the specification's observation
`<case-id>\t<op>\tv=<n>,<n>,...\tbranch=<label>`, in the format of
`verification/oracle/runner.rs`.

The arguments select values from small shared tables. Every output is computed by a definition
of `UPProtocol.Execution.Subscription` (`tag`, `decode`, `validTTL`, `validTopic`,
`Options.validFor`, `relay`, `alive`, `covers`, `mergeOptions`, `State.readUri`, `State.demand`,
`aggregate`, `stopDue`, `setAll`, `ageAll`, `leaveKey`, `sample`, `newCall`, `timeout`, `step`,
`supersede`, `currentStart`, `State.debt`, `needsStart`, `required`, `expiryStopDue`, `fanout`).
The policy facts the Rust binding caches (`remote`, `usesPeer`, `remoteForwarding`, the two
timeouts) are taken from the spec's own `Policy` functions here.

The refusal reasons of `TopicError`, `RelayError` and `StatusCodeError` are not in the spec, which
only refuses. `topicReason` and `relayReason` restate each rule on the spec's own values and check
the first failure on each supplied vector. Every vector also compares the spec verdict. A reason is
reported on refusals. Adjacent-rule tests live in the Rust API contract.

An accepted relay reports its topic twice: as its five numbers, with the authority name as its
position in `authorities`, and as the bytes of field 1 of `Relay.body`. The Rust side has only
`SubscriptionRelay::topic` to compute both from. We also compare both typed Options (presence
and value) used by `fields` on starts, and the absent pair on stops.

`age` is compared with `ageAll` at `max n s.now`, the instant `step (.tick n)` uses.

Two row updates are written inline because the spec states them inline: the bounded holder
join `h :: rows.filter (·.uri != h.uri)` of `acceptJoin`, refused when `H` other rows remain
(the core's capacity bound), and the departure rows `rows.filter (·.uri != k)` of `leaveKey`
(`leaveKey` itself also validates the topic and endpoints, which these recipes do not model).
-/

open UPProtocol UPProtocol.Execution UPProtocol.Execution.Subscription

namespace SubscriptionOracle

abbrev Reader := StateM (List Nat)

def nat : Reader Nat := do
  match (← get) with
  | [] => pure 0
  | x :: xs => set xs; pure x

def flag : Reader Bool := return (← nat) != 0

def pick (xs : List Nat) (i : Nat) : Nat := xs.getD i 0

def nows : List Nat := [0, 1, 999, 1000, 1001, 2000, 300000, 300001]
def exps : List Nat := [0, 1, 999, 1000, 1001, 2000, 253402300799999, 253402300800000]
def pers : List Nat := [0, 1, 5, 10, 4294967295]
def ttls : List Nat := [0, 1, 2, 300000, 4294967295, 4294967296, 18446744073709551615]
def services : List Nat := [0, 1, 65535, 9, 10]
def instances : List Nat := [0, 1, 65534, 65535]
def majors : List Nat := [0, 1, 255]
def resources : List Nat := [0, 1, 32767, 32768, 65535, 40000]
def endpoints : List Nat := [0, 1, 2, 65534, 65535]
def v3Timeouts : List Nat := [0, 300000, 400000]

def relation : Nat → Relation
  | 0 => .off
  | 1 => .pending
  | _ => .active

def relCode : Relation → Nat
  | .off => 0
  | .pending => 1
  | .active => 2

def relLabel : Option Relation → String
  | none => "unknown"
  | some .off => "off"
  | some .pending => "pending"
  | some .active => "active"

def phaseCode : Phase → Nat
  | .live => 0
  | .timedOut => 1
  | .queued => 2
  | .superseded => 3

def kindOf (n : Nat) : Kind := if n == 0 then .start else .stop
def kindCode : Kind → Nat
  | .start => 0
  | .stop => 1
def versionOf (n : Nat) : Version := if n == 0 then .v3 else .v4

def b (x : Bool) : List Nat := [if x then 1 else 0]
def optOut : Option Nat → List Nat
  | none => [0, 0]
  | some v => [1, v]

/-- `expiryKind expiryIndex periodKind periodIndex`. -/
def window : Reader Options := do
  let ek ← flag; let ei ← nat; let pk ← flag; let pi ← nat
  pure { expiry := if ek then some (pick exps ei) else none,
         period := if pk then some (pick pers pi).toUInt32 else none }

def windowOut (o : Options) : List Nat := optOut o.expiry ++ optOut (o.period.map UInt32.toNat)

/-! ## Policy and callers -/

structure Case where
  policy : Policy
  mask : Nat

/-- Caller key `k` names `⟨host, k, 1, 1, 0⟩`; bit `k` of the mask selects the local authority
`a` or the remote authority `c`. Distinct keys give distinct URIs. -/
def uriOf (mask k : Nat) : Uri := ⟨if (mask >>> k) % 2 == 1 then "a" else "c", k.toUInt16, 1, 1, 0⟩
def keyOf (u : Uri) : Nat := u.service.toNat

/-- `version topicSame sameNetwork sameImplementation localInstance peerInstance indefinite
v3Timeout rpc hostMask`. -/
def readPolicy : Reader Case := do
  let v ← nat; let topicSame ← flag; let sameNetwork ← flag; let sameImplementation ← flag
  let li ← nat; let pi ← nat; let indefinite ← flag; let v3t ← nat; let rpc ← nat; let mask ← nat
  pure { mask, policy :=
    { version := versionOf v, host := "a", topic := ⟨if topicSame then "a" else "b", 1, 1, 1, 32768⟩,
      sameNetwork, sameImplementation, localInstance := li.toUInt16, peerInstance := pi.toUInt16,
      orderedPeer := true, indefinite, v3Timeout := pick v3Timeouts v3t,
      rpcTimeout := if rpc == 0 then none else some (if rpc == 1 then 100 else 500000) } }

/-- `present key client status window lastKind lastIndex`. -/
def readHolder (c : Case) : Reader (Option Holder) := do
  let present ← flag; let key ← nat; let client ← nat; let status ← nat; let options ← window
  let lk ← flag; let li ← nat
  pure (if present then
    some { client, uri := uriOf c.mask key, status := relation status, options,
           last := if lk then some (pick nows li) else none }
  else none)

def holderOut (h : Holder) : List Nat :=
  [keyOf h.uri, h.client, relCode h.status] ++ windowOut h.options ++ optOut h.last

def rowsOut (rows : List Holder) : List Nat := rows.length :: rows.flatMap holderOut

/-- The holder rows after joining each present row, last first, into a table of capacity `cap`:
the join rows `h :: rows.filter (·.uri != h.uri)` of `acceptJoin`, refused when `cap` other rows
remain. -/
def joinAll (cap : Nat) (rows : List Holder) (hs : List (Option Holder)) : List Holder :=
  hs.reverse.foldl (fun acc o => match o with
    | none => acc
    | some h =>
      let others := acc.filter (·.uri != h.uri)
      if others.length ≥ cap then acc else h :: others) rows

def callOut (c : Call) : List Nat :=
  [c.id, c.episode, kindCode c.kind, c.due] ++ windowOut c.options ++ [phaseCode c.phase, c.seq, c.rpcDue]

def slotOut : Option Call → List Nat
  | none => [0]
  | some c => 1 :: callOut c

/-- The departure rows of `leaveKey`: every row of another caller. -/
def leaveRows (rows : List Holder) (k : Uri) : List Holder := rows.filter fun (h : Holder) => h.uri != k

/-- `now episode next seq window phase timerNow`: `newCall`, then the spec's own transitions to
`phase` (`timeout` at `timerNow`, `step … (.queue id)`, `supersede`). -/
def readCallWith (c : Case) (k : Kind) (overrideEp avoidId avoidSeq : Option Nat) :
    Reader (Call × Call) := do
  let now ← nat; let episode ← nat; let next ← nat; let seq ← nat; let options ← window
  let phase ← nat; let timerNow ← nat
  let p := c.policy
  let make := fun (episode next seq : Nat) =>
    let c0 := newCall p { now := pick nows now, episode, next, seq } k options
    let c1 := if phase ≥ 1 then timeout p (pick nows timerNow) c0.id c0 else c0
    let c2 := if phase == 2 then ((step p { calls := [c1] } (.queue c1.id)).calls.headD c1) else c1
    if phase == 3 then supersede c2 else c2
  let distinct := fun (n : Nat) (avoid : Option Nat) => if avoid == some n then n + 1 else n
  pure (make (overrideEp.getD episode) (distinct next avoidId) (distinct seq avoidSeq),
    make episode next seq)

def readCall (c : Case) (k : Kind) : Reader Call := do
  pure (← readCallWith c k none none none).2

/-- `now holders(4) remoteStatus estPresent est promised episode next unresolved pending confirmed
nextCmd failed remotePending seq peerSeqPresent peerSeq startPresent start stopPresent stop
stopFirst gapKey`. Remove the gap before deciding peer demand. Normalize the two slots
and advance the counters, retaining the raw start for a separate `required` query. -/
def readState (c : Case) : Reader (State × Call) := do
  let now ← nat
  let h0 ← readHolder c; let h1 ← readHolder c; let h2 ← readHolder c; let h3 ← readHolder c
  let remoteStatus ← nat; let estPresent ← flag; let est ← window; let promised ← window
  let episode ← nat; let next ← nat; let unresolved ← flag; let pending ← nat; let confirmed ← flag
  let nextCmd ← nat; let failed ← flag; let remotePending ← flag; let seq ← nat
  let psp ← flag; let ps ← nat
  let startPresent ← flag
  let (start, startRaw) ← readCallWith c .start (some episode) none none
  let stopPresent ← flag
  let (stop, _) ← readCallWith c .stop (some episode)
    (if startPresent then some start.id else none) (if startPresent then some start.seq else none)
  let stopFirst ← flag; let gapKey ← nat
  let holders := leaveRows (joinAll 4 [] [h0, h1, h2, h3]) (uriOf c.mask gapKey)
  let useStart := startPresent && holders.any (fun h => c.policy.usesPeer h.uri)
  let starts := if useStart then [start] else []
  let stops := if stopPresent then [stop] else []
  let next := max (max next (if useStart then start.id + 1 else 0)) (if stopPresent then stop.id + 1 else 0)
  let seq := max (max seq (if useStart then start.seq + 1 else 0)) (if stopPresent then stop.seq + 1 else 0)
  let seq := max seq (if psp then ps + 1 else 0)
  let s0 : State :=
    { now := pick nows now, holders,
      remoteStatus := relation remoteStatus,
      established := if estPresent then some est else none, promised, episode, next,
      calls := if stopFirst then stops ++ starts else starts ++ stops,
      unresolved, pendingStops := (List.range pending).map (· + 1),
      settledStops := if confirmed then [0] else [], latestStopCmd := if confirmed then some 0 else none,
      nextCmd, failed, remotePending, seq, peerSeq := if psp then some ps else none }
  pure (s0, startRaw)

def stateOut (s : State) : List Nat :=
  [s.now] ++ rowsOut s.holders ++ [relCode s.remoteStatus] ++
    (match s.established with | none => [0, 0, 0, 0, 0] | some o => 1 :: windowOut o) ++
    windowOut s.promised ++ [s.episode, s.next] ++
    slotOut (s.calls.filter (·.kind == .start)).head? ++ slotOut (s.calls.filter (·.kind == .stop)).head? ++
    b s.unresolved ++ [s.pendingStops.length] ++ b s.lastStopConfirmed ++
    [s.nextCmd] ++ b s.failed ++ b s.remotePending ++ [s.seq] ++ optOut s.peerSeq

/-! ## Operations -/

def authorityHost (cls second : Nat) : String :=
  match cls with
  | 0 => ""
  | 1 => "*"
  | 2 => if second == 0 then "a" else "b"
  | _ => if second == 0 then "A" else "B"

/-- The runner's authority table: a name's canonical key is its position. -/
def authorities : List String := ["", "*", "a", "b", "A", "B"]

/-- The topic a relay carries, field by field, then field 1 of the spec's own payload as bytes. -/
def topicOut (u : Uri) (r : Relay) : List Nat :=
  [authorities.idxOf u.host, u.service.toNat, u.instanceId.toNat, u.major.toNat, u.resource.toNat] ++
    (r.body.filter (·.1 == 1)).flatMap fun f => f.2.map UInt8.toNat

def topicOf (cls svc inst major res second : Nat) : Uri :=
  ⟨authorityHost cls second, (pick services svc).toUInt16, (pick instances inst).toUInt16,
    (pick majors major).toUInt8, (pick resources res).toUInt16⟩

/-- The departure decision of `leaveKey` for key `k` over `rows` (its `stopDue` call). -/
def leaveDue (p : Policy) (rows : List Holder) (k : Uri) : Bool :=
  let member := rows.find? (·.uri == k)
  p.usesPeer k && stopDue p ((member.map Holder.status).getD .off) member.isSome
    (rows.filter (·.uri != k)).isEmpty

/-- The first topic rule broken, in the order of Rust `TopicError`; `0` when none is. The number
must be `0` exactly when the spec's own `validTopic` holds. -/
def topicReason (v : Version) (u : Uri) : Nat × String :=
  if !validHost u.host then (1, "invalid_authority")
  else if u.host == "*" then (2, "wildcard_authority")
  else if v == .v4 && u.host == "" then (3, "local_authority")
  else if u.instanceId == 0 then (4, "zero_instance")
  else if v == .v3 && u.instanceId == 65535 then (5, "wildcard_instance")
  else if u.service == 65535 then (6, "wildcard_service")
  else if v == .v3 && u.major == 255 then (7, "wildcard_major")
  else if u.resource < 32768 then (8, "method_resource")
  else if u.resource == 65535 then (9, "wildcard_resource")
  else (0, "valid")

def concreteHost (h : String) : Bool := validHost h && h != "" && h != "*"

/-- The first relay rule broken, in the order of Rust `RelayError`; `0` when none is. The number
must be `0` exactly when the spec's own `relay` yields a relay. -/
def relayReason (v : Version) (host : String) (src dst : UInt16) (u : Uri) (k : Kind) (o : Options)
    (ttl : Nat) : Nat × String :=
  if !concreteHost host then (1, "source_authority")
  else if src == 0 || src == 65535 then (2, "source_instance")
  else if !concreteHost u.host then (3, "sink_authority")
  else if dst == 0 || dst == 65535 then (4, "sink_instance")
  else if (topicReason v u).1 != 0 then (10 + (topicReason v u).1, "topic")
  else if host == u.host && src == dst then (5, "shared_instance")
  else if ttl == 0 then (6, "zero_ttl")
  else if !validTTL ttl then (7, "ttl_too_long")
  else if !o.validFor k then (8, "expiration_too_late")
  else (0, if k == .start then "start" else "stop")

def evalOp : String → Reader (List Nat × String)
  | "codes" => do
    let v ← nat; let r ← nat; let present ← flag; let value ← nat
    let d := decode (versionOf v) (if present then some value else none)
    let missing := d.isNone && !present
    pure ([tag (versionOf v) (relation r)] ++ (d.elim [3] fun x => [relCode x]) ++
        (d.elim [if missing then 3 else 4] fun x => [relCode x]),
      if missing then "missing" else relLabel d)
  | "ttl" => do
    let ok := validTTL (pick ttls (← nat))
    pure (b ok, if ok then "valid" else "invalid")
  | "topic" => do
    let v ← nat; let cls ← nat; let svc ← nat; let inst ← nat; let major ← nat; let res ← nat
    let u := topicOf cls svc inst major res 1
    let (reason, label) := topicReason (versionOf v) u
    pure (b (validTopic (versionOf v) u) ++ [reason], label)
  | "admits" => do
    let k ← nat; let o ← window
    let ok := o.validFor (kindOf k)
    pure (b ok, if ok then "admitted" else "rejected")
  | "relay" => do
    let v ← nat; let k ← nat; let lcls ← nat; let src ← nat; let dst ← nat; let tcls ← nat
    let svc ← nat; let inst ← nat; let major ← nat; let res ← nat; let shared ← flag
    let o ← window; let ttl ← nat
    let host := authorityHost lcls 0
    let u := topicOf tcls svc inst major res (if shared then 0 else 1)
    let srcI := (pick endpoints src).toUInt16
    let dstI := (pick endpoints dst).toUInt16
    let (reason, label) := relayReason (versionOf v) host srcI dstI u (kindOf k) o (pick ttls ttl)
    match relay (versionOf v) host srcI dstI u (kindOf k) o (pick ttls ttl) with
    | none => pure ([0, reason], label)
    | some r =>
      pure ([1, reason, r.source.instanceId.toNat, r.sink.instanceId.toNat, r.source.major.toNat,
          r.sink.major.toNat, r.sink.resource.toNat, r.ttl, r.body.length] ++ r.body.map (·.1) ++ topicOut u r ++
          windowOut (if kindOf k == .start then o else {}), label)
  | "window" => do
    let a ← window; let c ← window; let now ← nat
    let cv := covers a c
    pure (b (alive (pick nows now) a) ++ b cv ++
        windowOut (mergeOptions a { client := 0, uri := ⟨"a", 0, 1, 1, 0⟩, options := c }),
      if cv then "covered" else "uncovered")
  | "table" => do
    let c ← readPolicy; let capIdx ← nat
    let h0 ← readHolder c; let h1 ← readHolder c; let h2 ← readHolder c; let h3 ← readHolder c
    let gapKey ← nat; let key ← nat; let nowI ← nat; let shared ← window; let rel ← nat
    let incoming ← readHolder c
    let p := c.policy
    let cap := capIdx + 1
    let s : State := { holders := leaveRows (joinAll cap [] [h0, h1, h2, h3]) (uriOf c.mask gapKey) }
    let now := pick nows nowI
    let k := uriOf c.mask key
    let (code, after) := match incoming with
      | none => (0, s.holders)
      | some h =>
        let others := s.holders.filter fun (x : Holder) => x.uri != h.uri
        if others.length ≥ cap then (2, s.holders) else (1, h :: others)
    let out := [s.holders.length] ++ b s.holders.isEmpty ++ [relCode (s.readUri p k)] ++
      b (!(s.demand p).isEmpty) ++ b (!(s.holders.filter fun (h : Holder) => alive now h.options).isEmpty) ++
      windowOut (aggregate p (s.demand p)) ++
      b (alive now shared && (s.demand p).all fun h => covers shared h.options) ++
      b (leaveDue p s.holders k) ++ rowsOut (setAll p s (relation rel)).holders ++
      rowsOut (s.holders.filter fun (h : Holder) => alive now h.options) ++
      rowsOut (leaveRows s.holders k) ++
      ((s.holders.find? fun (h : Holder) => h.uri == k).elim [0] fun h => 1 :: holderOut h) ++ [code] ++ rowsOut after
    pure (out, match code with | 0 => "none" | 1 => "joined" | _ => "full")
  | "sample" => do
    let c ← readPolicy; let nowI ← nat
    let h ← readHolder c
    match h with
    | none => pure ([0], "absent")
    | some h =>
      let after := sample c.policy { holders := [h], now := pick nows nowI }
      let due := after.log.any fun | .sampled id => id == h.client | _ => false
      pure (b due ++ rowsOut after.holders, if due then "due" else "held")
  | "call" => do
    let c ← readPolicy; let k ← nat
    let call ← readCall c (kindOf k)
    let timerNow ← nat; let timerId ← nat; let queueId ← nat
    let p := c.policy
    let timed := timeout p (pick nows timerNow) timerId call
    pure (callOut call ++ callOut (supersede call) ++ callOut timed ++
        callOut ((step p { calls := [call] } (.queue queueId)).calls.headD call),
      match call.phase with
      | .live => "live" | .timedOut => "timed_out" | .queued => "queued" | .superseded => "superseded")
  | "state" => do
    let c ← readPolicy
    let (s, startRaw) ← readState c
    let qI ← nat; let leaseAlive ← flag; let allocKind ← nat; let allocOptions ← window
    let fanRel ← nat; let fanOptions ← window; let timerId ← nat; let queueId ← nat
    let resetCode ← nat
    let p := c.policy
    let queryNow := pick nows qI
    let s := { s with leases := [⟨0, { expiry := some (if leaseAlive then queryNow else 0) }, none⟩] }
    let required? := fun (k : Kind) =>
      match (s.calls.filter (·.kind == k)).head? with
      | none => [0, 0]
      | some call => 1 :: b (required p s call)
    let needs := needsStart p s ((s.holders).filter fun x => p.usesPeer x.uri)
    let reset := step p s (.reset resetCode.toUInt16)
    let denied := reset.log.contains (.error .permissionDenied)
    let out := slotOut (currentStart s) ++ b s.debt ++ b needs ++ required? .start ++
      required? .stop ++ callOut (newCall p s (kindOf allocKind) allocOptions) ++
      b (expiryStopDue p s queryNow) ++ b (s.leases.any (alive queryNow ·.options)) ++ stateOut (ageAll p s (max queryNow s.now)) ++
      stateOut (fanout p s (relation fanRel) fanOptions 0) ++
      stateOut (step p s (.timer timerId)) ++ stateOut (step p s (.queue queueId)) ++
      [if denied then 1 else 0] ++ stateOut reset ++ b (required p s startRaw)
    pure (out, (if needs then "needs_start" else "covered") ++ (if denied then "_denied" else "_reset"))
  | _ => pure ([], "unknown")

def evalLine (line : String) : String :=
  match line.splitOn "\t" with
  | cid :: op :: args =>
    let nums := args.filterMap String.toNat?
    let ((out, label), _) := (evalOp op).run nums
    s!"{cid}\t{op}\tv={",".intercalate (out.map toString)}\tbranch={label}"
  | _ => line

end SubscriptionOracle

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut line ← stdin.getLine
  while line != "" do
    let l := line.trimAsciiEnd.toString
    if l != "" then stdout.putStrLn (SubscriptionOracle.evalLine l)
    line ← stdin.getLine
