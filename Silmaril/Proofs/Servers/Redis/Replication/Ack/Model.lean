module

public import Silmaril.Servers.Redis.Replication.Ack.Defs
import Silmaril.Servers.Redis.Replication.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Replication.Ack

open Silmaril.Servers
open Silmaril.Servers.Redis (Store Command Reply)
open Silmaril.Servers.Redis.Replication (Effect)
open Silmaril.Servers.Redis.Replication.Ack

variable {initial : Store} {c next final atCall observed : Config}
  {history : List Event} {request : WaitRequest} {count : Nat}

private theorem trace_append_iff {first second : List Event} :
    Trace c (first ++ second) final ↔
      ∃ middle, Trace c first middle ∧ Trace middle second final := by
  induction first generalizing c with
  | nil =>
    constructor
    · exact fun h => ⟨c, .nil c, h⟩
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

theorem trace_projects (h : Trace c history final) :
    Silmaril.Servers.Redis.Replication.Trace c.core (project history) final.core := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih =>
    cases step with
    | core step | tracked step _ => exact .cons step ih
    | sendAck | receiveAck => exact ih

private theorem core_step_progress {before after : Silmaril.Servers.Redis.Replication.Config}
    {e : Silmaril.Servers.Redis.Replication.Event}
    (h : Silmaril.Servers.Redis.Replication.Step before e after) :
    before.applied ≤ after.applied ∧ before.log <+: after.log := by
  cases h with
  | primary => exact ⟨Nat.le_refl _, ⟨_, rfl⟩⟩
  | followerRead => exact ⟨Nat.le_refl _, List.prefix_rfl⟩
  | deliver => exact ⟨Nat.le_succ _, List.prefix_rfl⟩

private theorem core_log_prefix (h : Trace c history final) : c.core.log <+: final.core.log := by
  induction h with
  | nil => exact List.prefix_rfl
  | cons step _ ih =>
    cases step with
    | core step | tracked step _ => exact (core_step_progress step).2.trans ih
    | sendAck | receiveAck => exact ih

private theorem offsets_from (h : Trace c history final)
    (ack : c.observedAck ≤ c.core.applied)
    (pending : ∀ offset, c.pendingAck = some offset → offset ≤ c.core.applied)
    (target : c.target ≤ c.core.log.length) :
    final.observedAck ≤ final.core.applied ∧
      (∀ offset, final.pendingAck = some offset → offset ≤ final.core.applied) ∧
      final.target ≤ final.core.log.length := by
  induction h with
  | nil => exact ⟨ack, pending, target⟩
  | @cons c _ _ _ _ step _ ih =>
    cases step with
    | core step =>
      obtain ⟨applied, log⟩ := core_step_progress step
      exact ih (ack.trans applied) (fun offset hs => (pending offset hs).trans applied)
        (target.trans log.length_le)
    | tracked step captured =>
      cases step with
      | @primary command allowed =>
        apply ih ack pending
        rw [← captured]
        cases effect : Effect.ofReply command (Silmaril.Servers.Redis.step c.core.primary command).1 with
        | none => simpa [Config.target, WriteTarget.ofCall, effect] using target
        | some => simp [Config.target, WriteTarget.ofCall, effect]
    | sendAck =>
      apply ih ack _ target
      intro offset hs
      exact (Option.some.inj hs).ge
    | receiveAck sampled =>
      exact ih (max_le ack (pending _ sampled)) (by simp) target

private theorem initial_offsets (h : Admissible initial history final) :
    final.observedAck ≤ final.core.applied ∧ final.target ≤ final.core.log.length := by
  have offsets := offsets_from h (Nat.le_refl 0) (by simp [Config.init]) (Nat.le_refl 0)
  exact ⟨offsets.1, offsets.2.2⟩

theorem observed_ack_bounds (h : Admissible initial history final) :
    final.observedAck ≤ final.core.applied ∧ final.core.applied ≤ final.core.log.length :=
  ⟨(initial_offsets h).1,
    (Silmaril.Servers.Redis.Replication.follower_prefix (trace_projects h)).1⟩

private theorem last_write_from (h : Trace c history final) :
    final.lastWrite = (history.filterMap Event.writeTarget).getLast?.or c.lastWrite := by
  induction h with
  | nil => rfl
  | @cons c next _ event rest step _ ih =>
    have update : next.lastWrite = event.writeTarget.or c.lastWrite := by cases step <;> rfl
    have writes : (List.filterMap Event.writeTarget (event :: rest)) =
        event.writeTarget.toList ++ rest.filterMap Event.writeTarget := by
      simp only [List.filterMap_cons]
      cases event.writeTarget <;> rfl
    rw [ih, update, writes, List.getLast?_append, Option.or_assoc]
    cases event.writeTarget <;> rfl

theorem last_write (h : Admissible initial history final) :
    final.lastWrite = (history.filterMap Event.writeTarget).getLast? := by
  rw [last_write_from h]
  cases (history.filterMap Event.writeTarget).getLast? <;> rfl

private theorem step_write_effect {op : State.Op Command Reply} {write : WriteTarget}
    (h : Step c (.tracked op (some write)) next) :
    write.callId = op.id ∧ Effect.ofReply op.req op.resp = some write.effect ∧
      write.offset = c.core.log.length + 1 ∧ next.core.log[write.offset - 1]? = some write.effect := by
  cases h with
  | tracked step captured =>
    cases step with
    | @primary command allowed =>
      cases effect : Effect.ofReply command (Silmaril.Servers.Redis.step c.core.primary command).1 with
      | none => simp [WriteTarget.ofCall, effect] at captured
      | some value =>
        simp [WriteTarget.ofCall, effect] at captured
        subst write
        simp

theorem tracked_write_effect {earlier later : List Event}
    {op : State.Op Command Reply} {write : WriteTarget}
    (h : Admissible initial (earlier ++ .tracked op (some write) :: later) final) :
    write.callId = op.id ∧ Effect.ofReply op.req op.resp = some write.effect ∧
      ∃ before, Admissible initial earlier before ∧
        write.offset = before.core.log.length + 1 ∧
        final.core.log[write.offset - 1]? = some write.effect := by
  obtain ⟨before, reached, suffix⟩ := trace_append_iff.mp h
  cases suffix with
  | cons step rest =>
    obtain ⟨hid, heffect, hoffset, hlog⟩ := step_write_effect step
    obtain ⟨extra, append⟩ := core_log_prefix rest
    refine ⟨hid, heffect, before, reached, hoffset, ?_⟩
    rw [← append, List.getElem?_append_left]
    · exact hlog
    · exact List.getElem?_eq_some_iff.mp hlog |>.1

private theorem wait_count (h : WaitReply request atCall observed count) :
    count = ackCount observed atCall.target := by
  cases h <;> rfl

theorem wait_reply_spec (h : WaitReply request atCall observed count) :
    count ≤ 1 ∧ (count = 1 ↔ atCall.target ≤ observed.observedAck) ∧
      (count = 0 ↔ observed.observedAck < atCall.target) ∧
      (request.replicas ≤ count ↔ request.replicas = 0 ∨
        (request.replicas = 1 ∧ atCall.target ≤ observed.observedAck)) := by
  rw [wait_count h]
  unfold ackCount
  split <;> omega

theorem wait_reply_prefix (invoked : Admissible initial history atCall)
    (reply : WaitReply request atCall observed count) (positive : 0 < count) :
    atCall.target ≤ observed.core.applied ∧
      atCall.core.log.take atCall.target <+: observed.core.log.take observed.core.applied ∧
      observed.core.follower = Effect.replay initial (observed.core.log.take observed.core.applied) := by
  have interval : ∃ between, Trace atCall between observed := by
    cases reply with
    | immediate => exact ⟨[], .nil _⟩
    | timeout _ _ _ _ trace _ => exact ⟨_, trace⟩
  obtain ⟨between, trace⟩ := interval
  have reached : Admissible initial (history ++ between) observed :=
    trace_append_iff.mpr ⟨atCall, invoked, trace⟩
  have spec := wait_reply_spec reply
  have one : count = 1 := Nat.le_antisymm spec.1 (Nat.succ_le_of_lt positive)
  have applied := (spec.2.1.mp one).trans (observed_ack_bounds reached).1
  have captured : observed.core.log.take atCall.target = atCall.core.log.take atCall.target := by
    obtain ⟨extra, append⟩ := core_log_prefix trace
    rw [← append, List.take_append_of_le_length (initial_offsets invoked).2]
  exact ⟨applied, captured ▸ List.take_prefix_take_left applied,
    (Silmaril.Servers.Redis.Replication.follower_prefix (trace_projects reached)).2⟩

theorem wait_reply_tracked_effect {write : WriteTarget} (invoked : Admissible initial history atCall)
    (tracked : atCall.lastWrite = some write) (reply : WaitReply request atCall observed count)
    (positive : 0 < count) :
    (observed.core.log.take observed.core.applied)[write.offset - 1]? = some write.effect := by
  have latest := List.mem_of_getLast? ((last_write invoked).symm.trans tracked)
  obtain ⟨event, member, capture⟩ := List.mem_filterMap.mp latest
  cases event with
  | core | sendAck | receiveAck => simp [Event.writeTarget] at capture
  | tracked op target =>
    change target = some write at capture
    subst target
    obtain ⟨earlier, later, shape⟩ := List.append_of_mem member
    have occurrence : Admissible initial (earlier ++ .tracked op (some write) :: later) atCall := by
      rwa [← shape]
    obtain ⟨_, _, _, _, offset, index⟩ := tracked_write_effect occurrence
    have captured : atCall.target = write.offset := by simp [Config.target, tracked]
    have inside : write.offset - 1 < atCall.target := by omega
    obtain ⟨extra, extended⟩ := (wait_reply_prefix invoked reply positive).2.1
    rw [← extended, List.getElem?_append_left]
    · exact (List.getElem?_take_of_lt inside).trans index
    · rwa [List.length_take, Nat.min_eq_left (initial_offsets invoked).2]

theorem positive_wait_allows_unfsynced (invoked : Admissible initial history atCall)
    (reply : WaitReply request atCall observed count) (positive : 0 < count)
    (nonempty : 0 < atCall.target) :
    atCall.target ≤ observed.core.applied ∧
      ∃ cut : FsyncCut observed, cut.localOffset < atCall.target ∧
        cut.followerOffset < atCall.target ∧ cut.localPrefix = [] ∧ cut.followerPrefix = [] :=
  ⟨(wait_reply_prefix invoked reply positive).1,
    ⟨⟨0, 0, Nat.zero_le _, Nat.zero_le _⟩, nonempty, nonempty, rfl, rfl⟩⟩

end Silmaril.Proofs.Servers.Redis.Replication.Ack
