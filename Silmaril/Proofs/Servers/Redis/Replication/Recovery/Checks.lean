module

import Silmaril.Servers.Redis.Replication.Ack.Thms
import Silmaril.Servers.Redis.Replication.Recovery.Thms

namespace Silmaril.Proofs.Servers.Redis.Replication.Recovery

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.Replication (Effect)
open Silmaril.Servers.Redis.Replication.Recovery

private def enabled (_ : Node) : Prop := True

private def setEvent : Replication.Ack.Event :=
  .tracked ⟨0, .set [1] [3], .ok⟩ (some ⟨0, 1, .set [1] [3]⟩)

private def ackEvents : List Replication.Ack.Event :=
  [setEvent, .core (.deliver 0), .sendAck 1, .receiveAck 1]

private def liveReads : List Replication.Ack.Event :=
  [.core (.primary ⟨1, .get [1], .bulk [3]⟩), .core (.followerRead 2 [1] (.bulk [3]))]

private theorem wait_and_reads :
    ∃ waited beforeCrash,
      Admissible enabled Store.empty (ackEvents.map Event.live) waited ∧
      Replication.Ack.WaitReply ⟨1, 0, true⟩ waited.ack waited.ack 1 ∧
      waited.ack.target = 1 ∧ waited.ack.lastWrite = some ⟨0, 1, .set [1] [3]⟩ ∧
      Trace enabled waited (liveReads.map Event.live) beforeCrash ∧
      beforeCrash.ack.core.log = [.set [1] [3]] ∧ beforeCrash.ack.core.applied = 1 ∧
      (∀ node, beforeCrash.stableOffset node = 0) := by
  refine ⟨?waited, ?beforeCrash, ?writeAndAck, ?waitReply, ?target, ?tracked, ?reads, ?state⟩
  case writeAndAck =>
    apply Trace.cons (.live (.tracked (.primary (command := .set [1] [3]) trivial) rfl))
    apply Trace.cons (.live (.core (.deliver (by decide))))
    apply Trace.cons (.live (.sendAck rfl))
    apply Trace.cons (.live (.receiveAck rfl))
    exact .nil _
  case waitReply => exact .immediate (.inl (by decide))
  case target => rfl
  case tracked => rfl
  case reads =>
    apply Trace.cons (.live (.core (.primary (command := .get [1]) trivial)))
    apply Trace.cons (.live (.core (.followerRead _ [1])))
    exact .nil _
  case state => exact ⟨rfl, rfl, fun _ => rfl⟩

theorem positive_wait_then_restart_miss :
    ∃ waited beforeCrash,
      Admissible enabled Store.empty (ackEvents.map Event.live) waited ∧
      Replication.Ack.WaitReply ⟨1, 0, true⟩ waited.ack waited.ack 1 ∧
      waited.ack.target = 1 ∧ waited.ack.lastWrite = some ⟨0, 1, .set [1] [3]⟩ ∧
      (waited.ack.core.log.take waited.ack.core.applied)[0]? = some (.set [1] [3]) ∧
      Trace enabled waited (liveReads.map Event.live) beforeCrash ∧
      ∀ node,
        let recovered := (Cut.restart node).observe Store.empty beforeCrash
        recovered.effects = [] ∧ (step recovered.store (.get [1])).1 = .null := by
  obtain ⟨waited, beforeCrash, started, waitedReply, target, tracked, reads, _, _, offsets⟩ :=
    wait_and_reads
  have applied := Replication.Ack.wait_reply_tracked_effect
    (admissible_projects started) tracked waitedReply (by decide)
  refine ⟨waited, beforeCrash, started, waitedReply, target, tracked, applied, reads, ?_⟩
  intro node
  simp [Cut.observe, Config.stablePrefix, offsets node, Effect.replay, step, Store.empty]

theorem fsync_covers_only_selected_node (node : Node) :
    ∃ waited beforeFsync beforeCrash,
      Admissible enabled Store.empty (ackEvents.map Event.live) waited ∧
      Replication.Ack.WaitReply ⟨1, 0, true⟩ waited.ack waited.ack 1 ∧
      Trace enabled waited (liveReads.map Event.live) beforeFsync ∧
      Trace enabled beforeFsync [.fsync node 1] beforeCrash ∧
      ∀ site,
        let recovered := (Cut.restart site).observe Store.empty beforeCrash
        (recovered.effects[0]? = some (.set [1] [3]) ↔ site = node) ∧
          (step recovered.store (.get [1])).1 = if site = node then .bulk [3] else .null := by
  obtain ⟨waited, beforeFsync, started, waitedReply, _, _, reads, log, applied, offsets⟩ :=
    wait_and_reads
  have appliedBound : 1 ≤ beforeFsync.appliedOffset node := by
    cases node <;> simp [Config.appliedOffset, log, applied]
  refine ⟨waited, beforeFsync, beforeFsync.setStableOffset node 1, started, waitedReply, reads,
    .cons (.fsync trivial (by rw [offsets node]; decide) appliedBound) (.nil _), ?_⟩
  intro site
  by_cases eq : site = node
  · simp [Cut.observe, Config.stablePrefix, Config.setStableOffset, eq, log, Effect.replay, step,
      Effect.apply, Store.write]
  · simp [Cut.observe, Config.stablePrefix, Config.setStableOffset, eq, log, offsets site,
      Effect.replay, step, Store.empty]

theorem recovered_effect_can_be_overwritten :
    ∃ final,
      Admissible enabled Store.empty
        [.live setEvent, .fsync .primary 1, .live (.core (.primary ⟨1, .set [1] [4], .ok⟩)),
         .fsync .primary 2] final ∧
      let recovered := (Cut.restart .primary).observe Store.empty final
      recovered.effects[0]? = some (.set [1] [3]) ∧ (step recovered.store (.get [1])).1 = .bulk [4] := by
  refine ⟨?final, ?history, ?observations⟩
  case history =>
    apply Trace.cons (.live (.tracked (.primary (command := .set [1] [3]) trivial) rfl))
    apply Trace.cons (.fsync trivial (by decide) (by decide))
    apply Trace.cons (.live (.core (.primary (command := .set [1] [4]) trivial)))
    apply Trace.cons (.fsync trivial (by decide) (by decide))
    exact .nil _
  case observations => exact ⟨rfl, rfl⟩

theorem select_lagging_follower_loses_replied_set :
    ∃ written,
      Admissible enabled Store.empty [.live setEvent] written ∧
      written.ack.target = 1 ∧ written.ack.observedAck = 0 ∧
      (step written.ack.core.primary (.get [1])).1 = .bulk [3] ∧
      let selected := Cut.selectFollower.observe Store.empty written
      selected.effects = [] ∧ (step selected.store (.get [1])).1 = .null := by
  refine ⟨?written, ?write, ?observations⟩
  case write =>
    apply Trace.cons (.live (.tracked (.primary (command := .set [1] [3]) trivial) rfl))
    exact .nil _
  case observations => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms Silmaril.Servers.Redis.Replication.Recovery.trace_projects
#print axioms Silmaril.Servers.Redis.Replication.Recovery.admissible_projects
#print axioms Silmaril.Servers.Redis.Replication.Recovery.lift_trace
#print axioms Silmaril.Servers.Redis.Replication.Recovery.stable_bounds
#print axioms Silmaril.Servers.Redis.Replication.Recovery.trace_stable_growth
#print axioms Silmaril.Servers.Redis.Replication.Recovery.live_trace_preserves_stable
#print axioms Silmaril.Servers.Redis.Replication.Recovery.restart_replays
#print axioms Silmaril.Servers.Redis.Replication.Recovery.recovered_effect_iff
#print axioms Silmaril.Servers.Redis.Replication.Recovery.selected_follower_replays
#print axioms positive_wait_then_restart_miss
#print axioms fsync_covers_only_selected_node
#print axioms recovered_effect_can_be_overwritten
#print axioms select_lagging_follower_loses_replied_set

end Silmaril.Proofs.Servers.Redis.Replication.Recovery
