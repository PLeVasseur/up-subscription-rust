-- SPDX-License-Identifier: Apache-2.0
import UpSubscriptionCore.State

/-!
# Direct last-holder residual-lease departure regression

Two reachable v4 spec states (`alone` and `mixed`) carry identical holder tables containing
one direct subscriber (`usesPeer = false`) and differ only in whether a residual upstream peer
lease survives from an earlier peer-dependent holder. When that last direct holder leaves,
`alone` must emit no remote Unsubscribe whereas `mixed` must emit one to release the residual
lease (unless a non-superseded stop is already open).

This module keeps both the spec-level regression and its concrete Rust correspondence through
`SubscriptionState::is_leave_stop_due` inside the release proof graph.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Execution UPProtocol.Execution.Subscription

namespace UpSubscriptionCore.LastHolder

/-- Default v4 remote topic policy (`host = "a"`, `topic = //b/1/1/8000`). -/
def policy : Policy := { version := .v4 }

/-- Matching Rust `TopicPolicy`. -/
def rustPolicy : relay.TopicPolicy := { version := .V4, remote := true, indefinite := true }

theorem rustPolicy_matches : PolicyMatches rustPolicy policy := ⟨rfl, by decide, rfl⟩

/-- Direct subscriber on the topic's own authority (`usesPeer = false`). -/
def direct : Uri := ⟨"b", 80, 1, 2, 0⟩

/-- Injective caller map assigning key `2` to `direct` and distinct named URIs to other keys. -/
def callerUri (k : Std.U64) : Uri :=
  if k.val = 2 then direct else ⟨String.ofList (List.replicate (k.val + 2) 'c'), 1, 1, 1, 0⟩

theorem callerUri_two : callerUri 2#u64 = direct := rfl

theorem callerUri_inj : Function.Injective callerUri := by
  have hne : ∀ n, String.ofList (List.replicate (n + 2) 'c') ≠ "b" := fun n h => by
    have := congrArg String.toList h
    simp [List.replicate_succ] at this
  intro x y h
  have hv : x.val = y.val := by
    simp only [callerUri] at h
    split at h <;> split at h
    · omega
    · exact absurd (congrArg Uri.host h).symm (hne _)
    · exact absurd (congrArg Uri.host h) (hne _)
    · have hlen := congrArg (String.length ∘ Uri.host) h
      simp at hlen
      exact hlen
  scalar_tac

/-- Reachable state where only the direct holder ever joined (no upstream lease). -/
def alone : State := run policy [.joinUri 2 direct {}]

/-- Reachable state where a peer holder joined and confirmed, the direct holder joined,
and the peer holder left while the direct holder kept the topic tracked. -/
def mixed : State :=
  run policy [.join 1 {}, .peer 0, .reply 0 (Reply.ok policy .active),
    .joinUri 2 direct {}, .leave 1]

/-- Summary of the departure of direct holder `2` from `s`. -/
def observe (s : State) : Nat × Bool × Bool × Bool × Nat × Nat × Bool × Bool :=
  let t := step policy s (.leave 2)
  (s.holders.length, s.read 2 == .active, s.peer.isSome,
    s.leases.any (alive s.now ·.options), s.next, t.next, t.holders.isEmpty,
    t.calls.any (fun c => c.kind == .stop))

/-- `alone` and `mixed` share identical holder rows on a remote v4 topic where the sole
holder does not use the peer. -/
theorem alone_mixed_same_holders :
    policy.remote = true ∧ policy.usesPeer direct = false ∧
      alone.holders = mixed.holders := by
  decide

/-- Departing the sole direct holder without a residual lease issues no stop. -/
theorem observe_alone :
    observe alone = (1, true, false, false, 0, 0, true, false) := by
  rfl

/-- Departing the sole direct holder with a live residual lease issues a stop. -/
theorem observe_mixed :
    observe mixed = (1, true, true, true, 1, 2, true, true) := by
  rfl

/-- Spec holder row shared by `alone` and `mixed`. -/
def directSpecHolder : Holder :=
  { client := 2, uri := direct, status := .active, options := {}, last := none }

/-- Rust subscriber row for direct holder `2`. -/
def directHolder : holders.SubscriberHolder :=
  { client_id := 2#u32
    caller_key := 2#u64
    uses_peer := false
    remote_forwarding := false
    status := .Active
    window := { expiry_ms := none, period_ms := none }
    last_sample_ms := none }

theorem directHolder_agree : HolderAgree policy callerUri directHolder :=
  ⟨by decide, by decide⟩

/-- Capacity-2 Rust holder table containing only `directHolder`. -/
def directTable : holders.HolderTable 2#usize :=
  { slots := Array.make 2#usize [{ holder := some directHolder }, { holder := none }] }

theorem directTable_abs : absHolders callerUri directTable = [directSpecHolder] := rfl

theorem directTable_agree : TableAgree policy callerUri directTable := by
  intro s hs h hh
  change s ∈ [some directHolder, none] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · cases hh; exact directHolder_agree
  · cases hh

/-- Rust `SubscriptionState` refining `alone`. -/
def rustAlone : state.SubscriptionState 2#usize :=
  { parts :=
    { now_ms := 0#u64, holders := directTable, remote_status := .Off, established := none,
      promised := { expiry_ms := none, period_ms := none }, episode := 0#u64,
      next_attempt_id := 0#u64, current_start := none, active_stop := none,
      stop_debt := { unresolved := false, pending_stop_count := 0#u32, latest_confirmed := false },
      next_stop_cmd := 0#u64, failed := false, remote_pending := false, sequence := 0#u64,
      peer_sequence := none } }

/-- Rust `SubscriptionState` refining `mixed` (same `holders` table as `rustAlone`). -/
def rustMixed : state.SubscriptionState 2#usize :=
  { parts :=
    { now_ms := 0#u64, holders := directTable, remote_status := .Active,
      established := some { expiry_ms := none, period_ms := none },
      promised := { expiry_ms := none, period_ms := none }, episode := 1#u64,
      next_attempt_id := 1#u64, current_start := none, active_stop := none,
      stop_debt := { unresolved := false, pending_stop_count := 0#u32, latest_confirmed := false },
      next_stop_cmd := 0#u64, failed := false, remote_pending := false, sequence := 1#u64,
      peer_sequence := some 0#u64 } }

private theorem alone_holders_eq : alone.holders = [directSpecHolder] := rfl
private theorem mixed_holders_eq : mixed.holders = [directSpecHolder] := rfl

theorem rustAlone_refines : Refines policy callerUri rustAlone alone :=
  { now := rfl, holders := alone_holders_eq.trans directTable_abs.symm, agree := directTable_agree,
    remoteStatus := rfl, established := rfl, promised := rfl, episode := rfl, next := rfl,
    starts := rfl, stops := rfl, unresolved := rfl, pending := rfl, confirmed := rfl,
    nextCmd := rfl, failed := rfl, remotePending := rfl, seq := rfl, peerSeq := rfl }

theorem rustMixed_refines : Refines policy callerUri rustMixed mixed :=
  { now := rfl, holders := mixed_holders_eq.trans directTable_abs.symm, agree := directTable_agree,
    remoteStatus := rfl, established := rfl, promised := rfl, episode := rfl, next := rfl,
    starts := rfl, stops := rfl, unresolved := rfl, pending := rfl, confirmed := rfl,
    nextCmd := rfl, failed := rfl, remotePending := rfl, seq := rfl, peerSeq := rfl }

private theorem alone_lease_alive : alone.leases.any (alive alone.now ·.options) = false := rfl
private theorem mixed_lease_alive : mixed.leases.any (alive mixed.now ·.options) = true := rfl
private theorem alone_leaveDue : leaveDue policy alone direct = false := rfl
private theorem mixed_leaveDue : leaveDue policy mixed direct = true := rfl

/-- Extracted Rust `SubscriptionState::is_leave_stop_due` distinguishes `alone` from `mixed`
despite identical holder tables, matching `leaveKey` on both reachable states. -/
theorem rust_alone_vs_mixed_leave_stop :
    rustAlone.parts.holders = rustMixed.parts.holders ∧
    state.SubscriptionState.impl.is_leave_stop_due rustAlone rustPolicy 2#u64 false = ok false ∧
    state.SubscriptionState.impl.is_leave_stop_due rustMixed rustPolicy 2#u64 true = ok true := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [SubscriptionState_is_leave_stop_due_spec policy callerUri callerUri_inj
      rustAlone alone rustAlone_refines rustPolicy rustPolicy_matches 2#u64 false
      alone_lease_alive.symm, callerUri_two, alone_leaveDue]
  · rw [SubscriptionState_is_leave_stop_due_spec policy callerUri callerUri_inj
      rustMixed mixed rustMixed_refines rustPolicy rustPolicy_matches 2#u64 true
      mixed_lease_alive.symm, callerUri_two, mixed_leaveDue]

/-- An open live stop in `mixed` suppresses a duplicate stop on direct last departure. -/
def liveStopAttempt : state.RemoteAttempt :=
  { wire_id := 0#u64, generation := 1#u64, command := .Unsubscribe, retry_due_ms := 300000#u64,
    options := { expiry_ms := none, period_ms := none }, lifecycle := .Live,
    transport_sequence := 0#u64, request_deadline_ms := 300000#u64 }

def supersededStopAttempt : state.RemoteAttempt :=
  { liveStopAttempt with lifecycle := .Superseded }

def liveStopCall : Call :=
  { id := 0, episode := 1, kind := .stop, due := 300000, options := {},
    phase := .live, seq := 0, rpcDue := 300000 }

def supersededStopCall : Call :=
  { liveStopCall with phase := .superseded }

private theorem liveStop_abs : absCall liveStopAttempt = liveStopCall := rfl
private theorem supersededStop_abs : absCall supersededStopAttempt = supersededStopCall := rfl

def rustMixedOpenStop : state.SubscriptionState 2#usize :=
  { parts := { rustMixed.parts with active_stop := some liveStopAttempt } }

def rustMixedSupersededStop : state.SubscriptionState 2#usize :=
  { parts := { rustMixed.parts with active_stop := some supersededStopAttempt } }

def mixedOpenStop : State := { mixed with calls := [liveStopCall] }
def mixedSupersededStop : State := { mixed with calls := [supersededStopCall] }

private theorem mixedOpenStop_leaveDue : leaveDue policy mixedOpenStop direct = false := rfl
private theorem mixedSupersededStop_leaveDue :
    leaveDue policy mixedSupersededStop direct = true := rfl

theorem rust_mixed_open_stop_blocks_and_superseded_allows :
    state.SubscriptionState.impl.is_leave_stop_due rustMixedOpenStop rustPolicy 2#u64 true = ok false ∧
    state.SubscriptionState.impl.is_leave_stop_due rustMixedSupersededStop rustPolicy 2#u64 true = ok true := by
  have hm : Refines policy callerUri rustMixedOpenStop mixedOpenStop :=
    { now := rustMixed_refines.now, holders := rustMixed_refines.holders,
      agree := directTable_agree, remoteStatus := rustMixed_refines.remoteStatus,
      established := rustMixed_refines.established, promised := rustMixed_refines.promised,
      episode := rustMixed_refines.episode, next := rustMixed_refines.next,
      starts := rfl, stops := by simp [mixedOpenStop, rustMixedOpenStop, liveStop_abs, liveStopCall],
      unresolved := rustMixed_refines.unresolved, pending := rustMixed_refines.pending,
      confirmed := rustMixed_refines.confirmed, nextCmd := rustMixed_refines.nextCmd,
      failed := rustMixed_refines.failed, remotePending := rustMixed_refines.remotePending,
      seq := rustMixed_refines.seq, peerSeq := rustMixed_refines.peerSeq }
  have hs : Refines policy callerUri rustMixedSupersededStop mixedSupersededStop :=
    { now := rustMixed_refines.now, holders := rustMixed_refines.holders,
      agree := directTable_agree, remoteStatus := rustMixed_refines.remoteStatus,
      established := rustMixed_refines.established, promised := rustMixed_refines.promised,
      episode := rustMixed_refines.episode, next := rustMixed_refines.next,
      starts := rfl,
      stops := by simp [mixedSupersededStop, rustMixedSupersededStop, supersededStop_abs,
        supersededStopCall, liveStopCall],
      unresolved := rustMixed_refines.unresolved, pending := rustMixed_refines.pending,
      confirmed := rustMixed_refines.confirmed, nextCmd := rustMixed_refines.nextCmd,
      failed := rustMixed_refines.failed, remotePending := rustMixed_refines.remotePending,
      seq := rustMixed_refines.seq, peerSeq := rustMixed_refines.peerSeq }
  constructor
  · rw [SubscriptionState_is_leave_stop_due_spec policy callerUri callerUri_inj
      rustMixedOpenStop mixedOpenStop hm rustPolicy rustPolicy_matches 2#u64 true
      mixed_lease_alive.symm, callerUri_two, mixedOpenStop_leaveDue]
  · rw [SubscriptionState_is_leave_stop_due_spec policy callerUri callerUri_inj
      rustMixedSupersededStop mixedSupersededStop hs rustPolicy rustPolicy_matches 2#u64 true
      mixed_lease_alive.symm, callerUri_two, mixedSupersededStop_leaveDue]

end UpSubscriptionCore.LastHolder
