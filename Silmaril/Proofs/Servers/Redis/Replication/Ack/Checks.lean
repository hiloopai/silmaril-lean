module

import Silmaril.Servers.Redis.Replication.Ack.Thms

namespace Silmaril.Proofs.Servers.Redis.Replication.Ack

open Silmaril.Servers.Redis (Store)
open Silmaril.Servers.Redis.Replication.Ack

theorem reply_apply_ack_lag :
    ∃ written applied sent acked,
      Admissible Store.empty [.tracked ⟨0, .set [1] [3], .ok⟩ (some ⟨0, 1, .set [1] [3]⟩)] written ∧
      Trace written [.core (.deliver 0)] applied ∧
      Trace applied [.sendAck 1] sent ∧
      Trace sent [.receiveAck 1] acked ∧
      written.target = 1 ∧ written.core.applied = 0 ∧
      applied.core.applied = 1 ∧ sent.observedAck = 0 ∧ acked.observedAck = 1 ∧
      WaitReply ⟨0, 0, true⟩ written written 0 ∧
      WaitReply ⟨1, 0, false⟩ applied applied 0 ∧
      WaitReply ⟨1, 0, true⟩ acked acked 1 ∧
      WaitReply ⟨2, 5, true⟩ written acked 1 := by
  refine ⟨?written, ?applied, ?sent, ?acked, ?write, ?deliver, ?send, ?receive, ?observations⟩
  case write =>
    apply Trace.cons (Step.tracked (.primary (command := .set [1] [3]) trivial) rfl)
    exact .nil _
  case deliver =>
    apply Trace.cons (Step.core (.deliver (by decide)))
    exact .nil _
  case send =>
    apply Trace.cons (Step.sendAck rfl)
    exact .nil _
  case receive =>
    apply Trace.cons (Step.receiveAck rfl)
    exact .nil _
  case observations =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, .immediate (.inl (by decide)), .immediate (.inr rfl),
      .immediate (.inl (by decide)), ?_⟩
    apply WaitReply.timeout (between := [.core (.deliver 0), .sendAck 1, .receiveAck 1])
      (elapsedMs := 6) rfl (by decide) (by decide) (by decide)
    · apply Trace.cons (Step.core (.deliver (by decide)))
      apply Trace.cons (Step.sendAck rfl)
      apply Trace.cons (Step.receiveAck rfl)
      exact .nil _
    · simp

theorem positive_wait_then_stale_read :
    ∃ acked final,
      Admissible Store.empty
        [.tracked ⟨0, .set [1] [3], .ok⟩ (some ⟨0, 1, .set [1] [3]⟩),
         .core (.deliver 0), .sendAck 1, .receiveAck 1] acked ∧
      WaitReply ⟨1, 0, true⟩ acked acked 1 ∧
      Trace acked
        [.tracked ⟨1, .set [1] [4], .ok⟩ (some ⟨1, 2, .set [1] [4]⟩),
         .core (.followerRead 2 [1] (.bulk [3]))] final ∧
      acked.target = 1 ∧ final.target = 2 ∧ final.core.applied = 1 ∧
      final.core.primary [1] = some (.string [4]) := by
  refine ⟨?acked, ?final, ?earlier, ?wait, ?later, ?state⟩
  case earlier =>
    apply Trace.cons (Step.tracked (.primary (command := .set [1] [3]) trivial) rfl)
    apply Trace.cons (Step.core (.deliver (by decide)))
    apply Trace.cons (Step.sendAck rfl)
    apply Trace.cons (Step.receiveAck rfl)
    exact .nil _
  case wait => exact .immediate (.inl (by decide))
  case later =>
    apply Trace.cons (Step.tracked (.primary (command := .set [1] [4]) trivial) rfl)
    apply Trace.cons (Step.core (.followerRead _ [1]))
    exact .nil _
  case state => exact ⟨rfl, rfl, rfl, rfl⟩

theorem last_write_survives_other_calls :
    ∃ final, Admissible Store.empty
      [.tracked ⟨0, .set [1] [3], .ok⟩ (some ⟨0, 1, .set [1] [3]⟩),
       .core (.primary ⟨1, .set [1] [4], .ok⟩),
       .tracked ⟨2, .get [1], .bulk [4]⟩ none,
       .tracked ⟨3, .del [2] [], .integer 0⟩ none] final ∧
      final.lastWrite = some ⟨0, 1, .set [1] [3]⟩ ∧ final.core.log.length = 2 := by
  refine ⟨?final, ?trace, ?state⟩
  case trace =>
    apply Trace.cons (Step.tracked (.primary (command := .set [1] [3]) trivial) rfl)
    apply Trace.cons (Step.core (.primary (command := .set [1] [4]) trivial))
    apply Trace.cons (Step.tracked (.primary (command := .get [1]) trivial) rfl)
    apply Trace.cons (Step.tracked (.primary (command := .del [2] []) trivial) rfl)
    exact .nil _
  case state => exact ⟨rfl, rfl⟩

theorem zero_wait_corners :
    let c := Config.init Store.empty
    WaitReply ⟨0, 0, true⟩ c c 1 ∧ WaitReply ⟨1, 0, true⟩ c c 1 ∧
      ∀ observed count, ¬ WaitReply ⟨2, 0, true⟩ c observed count := by
  refine ⟨.immediate (.inl (by decide)), .immediate (.inl (by decide)), ?_⟩
  intro observed count reply
  cases reply with
  | immediate eligible => rcases eligible with gate | deny <;> contradiction
  | timeout _ _ finite => exact Nat.not_lt_zero _ finite

#print axioms Silmaril.Servers.Redis.Replication.Ack.trace_projects
#print axioms Silmaril.Servers.Redis.Replication.Ack.admissible_projects
#print axioms Silmaril.Servers.Redis.Replication.Ack.observed_ack_bounds
#print axioms Silmaril.Servers.Redis.Replication.Ack.last_write
#print axioms Silmaril.Servers.Redis.Replication.Ack.tracked_write_effect
#print axioms Silmaril.Servers.Redis.Replication.Ack.wait_reply_spec
#print axioms Silmaril.Servers.Redis.Replication.Ack.wait_reply_prefix
#print axioms Silmaril.Servers.Redis.Replication.Ack.wait_reply_tracked_effect
#print axioms Silmaril.Servers.Redis.Replication.Ack.positive_wait_allows_unfsynced
#print axioms reply_apply_ack_lag
#print axioms positive_wait_then_stale_read
#print axioms last_write_survives_other_calls
#print axioms zero_wait_corners

end Silmaril.Proofs.Servers.Redis.Replication.Ack
