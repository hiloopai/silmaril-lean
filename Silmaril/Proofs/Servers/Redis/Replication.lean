module

public import Silmaril.Servers.Redis.Replication.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Replication

open Silmaril.Servers Silmaril.Servers.Redis Silmaril.Servers.Redis.Replication

variable {initial : Store} {c final : Config} {history : List Event}

theorem trace_append_iff {first second : List Event} :
    Trace c (first ++ second) final ↔
      ∃ middle, Trace c first middle ∧ Trace middle second final := by
  induction first generalizing c with
  | nil =>
    constructor
    · intro h
      exact ⟨c, .nil c, h⟩
    · rintro ⟨_, h, tail⟩
      cases h
      exact tail
  | cons event rest ih =>
    constructor
    · intro h
      cases h with
      | cons step tail =>
        obtain ⟨middle, head, tail⟩ := ih.mp tail
        exact ⟨middle, .cons step head, tail⟩
    · rintro ⟨middle, head, tail⟩
      cases head with
      | cons step rest => exact .cons step (ih.mpr ⟨middle, rest, tail⟩)

private theorem occurrence_ids_from (h : Trace c history final) :
    callIds history = List.range' c.nextCall (callIds history).length := by
  induction h with
  | nil => rfl
  | cons step _ ih =>
    cases step <;> simpa [callIds, List.range'_succ] using ih

theorem occurrence_ids (h : Admissible initial history final) :
    (callIds history).Nodup := by
  rw [occurrence_ids_from h]
  exact List.nodup_range'

private theorem primary_projection_from (h : Trace c history final) :
    run c.primary (primarySchedule history) = (primaryOps history, final.primary) := by
  induction h with
  | nil => rfl
  | cons step _ ih =>
    cases step with
    | primary allowed =>
      simp only [primarySchedule, primaryOps, List.filterMap_cons, List.map_cons,
        run, runSchedule] at ih ⊢
      rw [ih]
    | followerRead => exact ih
    | deliver => exact ih

theorem primary_projection (h : Admissible initial history final) :
    run initial (primarySchedule history) = (primaryOps history, final.primary) :=
  primary_projection_from h

private theorem effect_log_from (h : Trace c history final) :
    final.log = c.log ++ (primaryOps history).filterMap (fun op => Effect.ofReply op.req op.resp) := by
  induction h with
  | nil => simp [primaryOps]
  | cons step _ ih =>
    cases step with
    | primary allowed =>
      simp only [primaryOps, List.filterMap_cons] at ih ⊢
      rw [ih, List.append_assoc]
      cases Effect.ofReply _ _ <;> rfl
    | followerRead => exact ih
    | deliver => exact ih

theorem effect_log (h : Admissible initial history final) :
    final.log = (primaryOps history).filterMap (fun op => Effect.ofReply op.req op.resp) := by
  simpa only [Config.init, List.nil_append] using effect_log_from h

private theorem replay_append (store : Store) (first second : List Effect) :
    Effect.replay store (first ++ second) = Effect.replay (Effect.replay store first) second :=
  List.foldl_append

private theorem step_replay (store : Store) {command : Command} (h : Allowed command) :
    Effect.replay store (Effect.ofReply command (Redis.step store command).1).toList =
      (Redis.step store command).2 := by
  cases command with
  | get key =>
    cases entry : store key with
    | none => simp [Redis.step, entry, Effect.ofReply, Effect.replay]
    | some value => cases value <;> simp [Redis.step, entry, Effect.ofReply, Effect.replay]
  | set => rfl
  | del key more =>
    cases more with
    | nil =>
      cases entry : store key <;>
        simp [Redis.step, deleteKeys, entry, Effect.ofReply, Effect.replay, Effect.apply]
    | cons => cases h
  | lpush | lpop => cases h

private theorem primary_replay_from (h : Trace c history final)
    (heq : c.primary = Effect.replay initial c.log) :
    final.primary = Effect.replay initial final.log := by
  induction h with
  | nil => exact heq
  | cons step _ ih =>
    apply ih
    cases step with
    | primary allowed =>
      simp only
      rw [replay_append, ← heq, step_replay _ allowed]
    | followerRead => exact heq
    | deliver => exact heq

theorem primary_replay (h : Admissible initial history final) :
    final.primary = Effect.replay initial final.log :=
  primary_replay_from h rfl

private theorem follower_prefix_from (h : Trace c history final)
    (bound : c.applied ≤ c.log.length)
    (heq : c.follower = Effect.replay initial (c.log.take c.applied)) :
    final.applied ≤ final.log.length ∧
      final.follower = Effect.replay initial (final.log.take final.applied) := by
  induction h with
  | nil => exact ⟨bound, heq⟩
  | cons step _ ih =>
    apply ih
    · cases step with
      | primary allowed => exact bound.trans (by simp)
      | followerRead => exact bound
      | deliver pending => exact pending
    · cases step with
      | primary allowed =>
        simpa only [List.take_append_of_le_length bound] using heq
      | followerRead => exact heq
      | deliver pending =>
        simp only [List.take_succ_eq_append_getElem pending, replay_append]
        rw [← heq]
        rfl

theorem follower_prefix (h : Admissible initial history final) :
    final.applied ≤ final.log.length ∧
      final.follower = Effect.replay initial (final.log.take final.applied) :=
  follower_prefix_from h (Nat.zero_le _) rfl

theorem follower_read_from_prefix {earlier suffix : List Event} {id : Nat} {key : Key}
    {reply : Reply} (h : Admissible initial (earlier ++ .followerRead id key reply :: suffix) final) :
    ∃ before after, Admissible initial earlier before ∧
      Step before (.followerRead id key reply) after ∧ Trace after suffix final ∧
      reply = (Redis.step (Effect.replay initial (before.log.take before.applied)) (.get key)).1 := by
  obtain ⟨before, head, tail⟩ := trace_append_iff.mp h
  cases tail with
  | cons step tail =>
    refine ⟨before, _, head, step, tail, ?_⟩
    cases step
    rw [← (follower_prefix head).2]

private theorem deliver_count (c : Config) (count : Nat)
    (bound : c.applied + count ≤ c.log.length) :
    ∃ final, Trace c (deliveries c.applied count) final ∧
      final.applied = c.applied + count ∧ final.log = c.log ∧ final.primary = c.primary := by
  induction count generalizing c with
  | zero => exact ⟨c, .nil c, rfl, rfl, rfl⟩
  | succ count ih =>
    have pending : c.applied < c.log.length := by omega
    let next := { c with
      follower := c.log[c.applied].apply c.follower
      applied := c.applied + 1 }
    have nextBound : next.applied + count ≤ next.log.length := by
      change (c.applied + 1) + count ≤ c.log.length
      omega
    obtain ⟨final, tail, applied, log, primary⟩ := ih next nextBound
    have first : Step c (.deliver c.applied) next := .deliver pending
    refine ⟨final, ?_, ?_, log, primary⟩
    · exact .cons first tail
    · change final.applied = (c.applied + 1) + count at applied
      omega

theorem catch_up (h : Admissible initial history c) :
    ∃ final, Trace c (deliveries c.applied (c.log.length - c.applied)) final ∧
      final.log = c.log ∧ final.applied = c.log.length ∧
      final.primary = c.primary ∧ final.follower = final.primary ∧
      ∀ key, (Redis.step final.follower (.get key)).1 = (Redis.step final.primary (.get key)).1 := by
  have length : c.applied + (c.log.length - c.applied) = c.log.length :=
    Nat.add_sub_of_le (follower_prefix h).1
  obtain ⟨final, suffix, applied, log, primary⟩ :=
    deliver_count c (c.log.length - c.applied) length.le
  have hfinal : Admissible initial (history ++ deliveries c.applied (c.log.length - c.applied)) final :=
    trace_append_iff.mpr ⟨c, h, suffix⟩
  have allApplied : final.applied = final.log.length := applied.trans (length.trans (congrArg List.length log.symm))
  have same : final.follower = final.primary := by
    rw [(follower_prefix hfinal).2, allApplied, List.take_length, primary_replay hfinal]
  exact ⟨final, suffix, log, applied.trans length, primary, same, fun _ => by rw [same]⟩

theorem stale_read_after_write :
    (∃ final, Admissible Store.empty
      [.primary ⟨0, .set [1] [2], .ok⟩, .followerRead 1 [1] .null] final ∧
      final.applied = 0 ∧ final.log = [.set [1] [2]]) ∧
    (run Store.empty [(0, .set [1] [2]), (1, .get [1])]).1 =
      [⟨0, .set [1] [2], .ok⟩, ⟨1, .get [1], .bulk [2]⟩] := by
  refine ⟨?_, rfl⟩
  exact ⟨_, .cons (.primary (command := .set [1] [2]) trivial)
    (.cons (.followerRead _ [1]) (.nil _)), rfl, rfl⟩

end Silmaril.Proofs.Servers.Redis.Replication
