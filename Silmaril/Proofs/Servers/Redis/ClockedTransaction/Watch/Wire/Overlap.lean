module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Overlap.Defs
import Silmaril.Servers.Redis.ClockedTransaction.Watch.Overlap.Thms
import Silmaril.Servers.Redis.ClockedTransaction.Thms
import Silmaril.Servers.Redis.ClockedTransaction.Wire.Thms
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.Replay

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire

open Silmaril.Servers.Redis hiding Observation Reply
open Silmaril.Servers.Redis.ClockedTransaction.Watch hiding Input
open Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire hiding Exclusion
open Silmaril.Servers.Redis.Data (Limits)
open Silmaril.Servers.Redis.ClockedSession.Wire (Schedule call? shape)

private theorem step_b4 (limits : Limits) (s : ClockedTransaction.State)
    (event : Input) (base : ClockedTransaction.Observation) (typed : toB4 event = some base.event)
    (admitted : StepAdmittedB4 limits s base.event)
    (ran : ClockedTransaction.Atomic limits s base.event base.reply base.slots base.after) :
    ∃ result, TypedStep limits (State.ofB4 s) (toTyped event) result ∧ AgreesB4 ⟨event, result⟩ base := by
  obtain ⟨b, answer, slots, next⟩ := base
  have equation := (ClockedTransaction.runStep_iff limits s next b answer slots).mpr ran
  cases event with
  | advance now =>
    cases typed
    obtain ⟨b4, successful⟩ := advance_b4 limits s now admitted
    rw [b4] at equation
    cases equation
    exact ⟨_, (typedStep_iff ..).mp successful, rfl, rfl, rfl, rfl⟩
  | sample db key =>
    cases typed
    obtain ⟨before, selected⟩ := Option.isSome_iff_exists.mp admitted
    obtain ⟨effects, b4, successful⟩ := sample_b4 limits s db key before selected
    rw [b4] at equation
    cases equation
    exact ⟨_, (typedStep_iff ..).mp successful, rfl, rfl, rfl, rfl⟩
  | call call =>
    cases kind : call.command.action with
    | watch | unwatch | wrongArity => simp [toB4, kind] at typed
    | transaction action =>
      have same : b = .call (call.map fun _ => action) := by
        simpa [toB4, kind] using typed.symm
      subst b
      have eq : (call.map (fun _ => action)).map Action.transaction = call.map Frame.action := by
        simp only [Invocation.map, kind]
      obtain ⟨result, got, related⟩ := dispatch_b4 limits s (call.map fun _ => action) admitted
      rw [eq] at got
      have b4 :
          ClockedTransaction.runStep limits s (.call (call.map fun _ => action)) =
            some (some (ClockedTransaction.dispatch limits s (call.map fun _ => action)).1,
              (ClockedTransaction.dispatch limits s (call.map fun _ => action)).2) := rfl
      rw [b4] at equation
      cases equation
      exact ⟨result, .call got, typed, related⟩

theorem replay_b4 (limits : Limits) (s final : ClockedTransaction.State) (events : List Input)
    (baseEvents : List ClockedTransaction.Input) (baseLog : List ClockedTransaction.Observation)
    (projection : events.mapM toB4 = some baseEvents)
    (replay : ClockedTransaction.Replay limits s baseEvents baseLog final)
    (admitted : LogAdmittedB4 limits s baseLog) :
    ∃ log, Replay limits (State.ofB4 s) events log (State.ofB4 final) ∧
      List.Forall₂ AgreesB4 log baseLog := by
  induction replay generalizing events with
  | nil =>
    cases events with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons event events =>
      simp [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, pure] at projection
  | @cons s next final base reply slots baseEvents baseLog step rest ih =>
    cases events with
    | nil => simp [pure] at projection
    | cons event events =>
      cases head : toB4 event with
      | none => simp [List.mapM_cons, head, Bind.bind, Option.bind] at projection
      | some selected =>
        cases tail : events.mapM toB4 with
        | none => simp [List.mapM_cons, head, tail, Bind.bind, Option.bind] at projection
        | some tape =>
          simp [List.mapM_cons, head, tail, Bind.bind, Option.bind, pure] at projection
          obtain ⟨rfl, rfl⟩ := projection
          obtain ⟨eligible, later⟩ := admitted
          obtain ⟨result, ran, agrees⟩ := step_b4 limits s event _ head eligible step
          obtain ⟨log, replay, pairs⟩ := ih events tail later
          have nextState : result.after = State.ofB4 next := agrees.2.2.2
          rw [← nextState] at replay
          exact ⟨_, .cons ran replay, .cons agrees pairs⟩

theorem decode_b4 (limits : Limits) (argv : List Bytes) (action : ClockedTransaction.Action)
    (ordinary : control? limits argv = none) :
    decode limits argv = .ok (.transaction action) ↔
      ClockedTransaction.Wire.decode limits argv = .ok action ∧ supportedB4 action = true := by
  rw [decode_iff]
  simp [Parses, ordinary, ← ClockedTransaction.Wire.decode_iff]

theorem runWire_from_b4 (limits : Limits) (s : ClockedSession.Server) (clients : List ClientLog)
    (schedule : Schedule) (history order : History Frame) (events : List Input)
    (baseEvents : List ClockedTransaction.Input) (baseLog : List ClockedTransaction.Observation)
    (final : ClockedTransaction.State)
    (framed : Framed limits clients history)
    (selected : Trace.scSchedule? history (schedule.filterMap call?) = some order)
    (positions : ClockedTransaction.Wire.tape schedule order = some events)
    (projection : events.mapM toB4 = some baseEvents)
    (replayed : ClockedTransaction.Replay limits (.start s) baseEvents baseLog final)
    (admitted : LogAdmittedB4 limits (.start s) baseLog) :
    ∃ log, runWire limits s clients schedule = .ok (log, State.ofB4 final) ∧
      List.Forall₂ AgreesB4 log baseLog := by
  obtain ⟨log, watched, agrees⟩ := replay_b4 limits (.start s) final events baseEvents baseLog
    projection replayed admitted
  obtain ⟨calls, fixed⟩ := (ClockedTransaction.Wire.tape_iff ..).mp positions
  exact ⟨log, (runWire_iff ..).mpr ⟨history, order, events, framed, selected, calls, fixed, watched⟩, agrees⟩

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire
