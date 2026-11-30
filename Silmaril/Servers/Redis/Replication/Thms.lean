module

public import Silmaril.Servers.Redis.Replication.Defs
import Silmaril.Servers.Redis.Thms
import Silmaril.Proofs.Servers.Redis.Replication

public section

namespace Silmaril.Servers.Redis.Replication

variable {initial : Store} {c final : Config} {history : List Event}

theorem trace_append_iff {first second : List Event} :
    Trace c (first ++ second) final ↔
      ∃ middle, Trace c first middle ∧ Trace middle second final :=
  Proofs.Servers.Redis.Replication.trace_append_iff

/-- Completed calls have distinct identities even across the two sites. -/
theorem occurrence_ids (h : Admissible initial history final) :
    (callIds history).Nodup :=
  Proofs.Servers.Redis.Replication.occurrence_ids h

/-- Delivery consumes precisely the next available effect. -/
theorem delivery_index {index : Nat} (h : Step c (.deliver index) final) :
    index = c.applied ∧ index < c.log.length ∧ final.applied = index + 1 := by
  cases h with
  | deliver pending => exact ⟨rfl, pending, rfl⟩

/-- The primary projection is the core run in schedule order, including exact replies and store. -/
theorem primary_projection (h : Admissible initial history final) :
    run initial (primarySchedule history) = (primaryOps history, final.primary) :=
  Proofs.Servers.Redis.Replication.primary_projection h

theorem primary_legal (h : Admissible initial history final) :
    State.Legal atomic initial (primaryOps history) final.primary := by
  simpa only [primary_projection h] using run_legal initial (primarySchedule history)

/-- The log contains the primary's applied writes in execution order. -/
theorem effect_log (h : Admissible initial history final) :
    final.log = (primaryOps history).filterMap (fun op => Effect.ofReply op.req op.resp) :=
  Proofs.Servers.Redis.Replication.effect_log h

theorem primary_replay (h : Admissible initial history final) :
    final.primary = Effect.replay initial final.log :=
  Proofs.Servers.Redis.Replication.primary_replay h

/-- The follower store replays the prefix ending at its applied-effect count. -/
theorem follower_prefix (h : Admissible initial history final) :
    final.applied ≤ final.log.length ∧
      final.follower = Effect.replay initial (final.log.take final.applied) :=
  Proofs.Servers.Redis.Replication.follower_prefix h

/-- Each follower GET returns the core reply at the prefix applied before that call. -/
theorem follower_read_from_prefix {earlier suffix : List Event} {id : Nat} {key : Key}
    {reply : Reply} (h : Admissible initial (earlier ++ .followerRead id key reply :: suffix) final) :
    ∃ before after, Admissible initial earlier before ∧
      Step before (.followerRead id key reply) after ∧ Trace after suffix final ∧
      reply = (Redis.step (Effect.replay initial (before.log.take before.applied)) (.get key)).1 :=
  Proofs.Servers.Redis.Replication.follower_read_from_prefix h

/-- Once primary calls cease, delivering every remaining effect suffices for store and GET
reply equality. The suffix is an available finite schedule. -/
theorem catch_up (h : Admissible initial history c) :
    ∃ final, Trace c (deliveries c.applied (c.log.length - c.applied)) final ∧
      final.log = c.log ∧ final.applied = c.log.length ∧
      final.primary = c.primary ∧ final.follower = final.primary ∧
      ∀ key, (Redis.step final.follower (.get key)).1 = (Redis.step final.primary (.get key)).1 :=
  Proofs.Servers.Redis.Replication.catch_up h

/-- A follower GET after a completed SET can miss before delivery. A standalone run
of the same commands in that order returns the written value. -/
theorem stale_read_after_write :
    (∃ final, Admissible Store.empty
      [.primary ⟨0, .set [1] [2], .ok⟩, .followerRead 1 [1] .null] final ∧
      final.applied = 0 ∧ final.log = [.set [1] [2]]) ∧
    (run Store.empty [(0, .set [1] [2]), (1, .get [1])]).1 =
      [⟨0, .set [1] [2], .ok⟩, ⟨1, .get [1], .bulk [2]⟩] :=
  Proofs.Servers.Redis.Replication.stale_read_after_write

end Silmaril.Servers.Redis.Replication
