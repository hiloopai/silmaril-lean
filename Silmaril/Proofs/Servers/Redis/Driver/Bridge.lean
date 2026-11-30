module

public import Silmaril.Servers.Redis.Driver.Defs
import Silmaril.Servers.Redis.Syntax.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Driver

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.Driver

theorem ofArgv_iff (argv : List Bytes) (action : Action) :
    Action.ofArgv argv = action ↔ Action.Matches argv action := by
  constructor
  · rintro rfl
    cases argv with
    | nil => exact .blank
    | cons word args =>
      cases parsed : Syntax.parse (word :: args) with
      | ok command => simpa [Action.ofArgv, parsed] using
          Action.Matches.accepted ((Syntax.parse_iff ..).mp parsed)
      | error reason => simpa [Action.ofArgv, parsed] using
          Action.Matches.rejected (by simp) parsed
  · intro h
    cases h with
    | blank => rfl
    | accepted parsed =>
      have read := (Syntax.parse_iff ..).mpr parsed
      cases argv with
      | nil => cases read
      | cons word args => simp [Action.ofArgv, read]
    | rejected nonempty rejected =>
      cases argv with
      | nil => exact (nonempty rfl).elim
      | cons word args => simp [Action.ofArgv, rejected]

theorem driveFrame_complete_iff (store : Store) (id : Nat) (bytes : Bytes)
    (event : Event) (rest : Bytes) (next : Store) :
    driveFrame wireDecoder store id bytes = (.ok (event, rest), next) ↔
      ∃ wire action, FramedAction wire action ∧ bytes = wire ++ rest ∧
        dispatch store id action = (event, next) := by
  constructor
  · intro driven
    cases read : Wire.readFrame bytes with
    | error reason => simp [driveFrame, wireDecoder, read] at driven
    | ok result =>
      obtain ⟨argv, suffix⟩ := result
      simp [driveFrame, wireDecoder, read, Prod.mk.injEq] at driven
      obtain ⟨wire, frame, rfl⟩ := (Wire.readFrame_iff ..).mp read
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := driven
      exact ⟨wire, Action.ofArgv argv, ⟨argv, frame, (ofArgv_iff ..).mp rfl⟩, rfl,
        (Prod.eta _).symm⟩
  · rintro ⟨wire, action, ⟨argv, frame, parsed⟩, splitAt, dispatched⟩
    have read := (Wire.readFrame_iff bytes argv rest).mpr ⟨wire, frame, splitAt⟩
    simp [driveFrame, wireDecoder, read, (ofArgv_iff ..).mpr parsed, dispatched]

theorem driveFrame_blocked (store : Store) (id : Nat) {bytes : Bytes}
    {reason : Resp.FramingError} (h : Wire.readFrame bytes = .error reason) :
    driveFrame wireDecoder store id bytes = (.error (reason, bytes), store) := by
  simp [driveFrame, wireDecoder, h]

private theorem scan_sound (bytes : Bytes) :
    Frames bytes (scan wireDecoder bytes).1 (scan wireDecoder bytes).2 := by
  by_cases empty : bytes = []
  · subst bytes
    rw [scan, ite_eq_left rfl]
    exact .drained
  · rw [scan, ite_eq_right empty]
    cases read : Wire.readFrame bytes with
    | error reason =>
      rw [show wireDecoder.read bytes = .error reason from read]
      exact .blocked empty read
    | ok result =>
      obtain ⟨argv, rest⟩ := result
      rw [show wireDecoder.read bytes = .ok (argv, rest) from read]
      have smaller := Wire.readFrame_progress read
      have ih := scan_sound rest
      obtain ⟨wire, frame, splitAt⟩ := (Wire.readFrame_iff ..).mp read
      rw [splitAt]
      exact .cons ⟨argv, frame, (ofArgv_iff ..).mp rfl⟩ ih
termination_by bytes.length

theorem scan_iff (bytes : Bytes) (actions : List Action) (remainder : Remainder) :
    scan wireDecoder bytes = (actions, remainder) ↔ Frames bytes actions remainder := by
  constructor
  · intro h
    simpa only [h] using scan_sound bytes
  · intro frames
    induction frames with
    | drained => rw [scan, ite_eq_left rfl]
    | blocked nonempty read =>
      rw [scan, ite_eq_right nonempty, show wireDecoder.read _ = .error _ from read]
    | @cons wire rest action actions remainder framed frames ih =>
      obtain ⟨argv, frame, parsed⟩ := framed
      have read := (Wire.readFrame_iff (wire ++ rest) argv rest).mpr ⟨wire, frame, rfl⟩
      have nonempty : wire ++ rest ≠ [] := by
        have smaller := Wire.readFrame_progress read
        intro empty
        simp [empty] at smaller
      rw [scan, ite_eq_right nonempty, show wireDecoder.read _ = .ok (argv, rest) from read]
      dsimp only
      rw [ih, (ofArgv_iff ..).mpr parsed]

theorem frames_split {bytes : Bytes} {actions : List Action} {remainder : Remainder}
    (h : Frames bytes actions remainder) :
    ∃ wires, List.Forall₂ FramedAction wires actions ∧ bytes = wires.flatten ++ remainder.bytes := by
  induction h with
  | drained => exact ⟨[], .nil, rfl⟩
  | blocked => exact ⟨[], .nil, rfl⟩
  | @cons wire rest action actions remainder framed frames ih =>
    obtain ⟨wires, matching, splitAt⟩ := ih
    refine ⟨wire :: wires, .cons framed matching, ?_⟩
    simp only [List.flatten_cons, List.append_assoc, ← splitAt]

private theorem execute_cons (store : Store) (id : Nat) (action : Action) (actions : List Action) :
    execute store id (action :: actions) =
      let (event, next) := dispatch store id action
      let (events, final) := execute next (id + 1) actions
      (event :: events, final) := by
  simp only [execute, List.zipIdx_cons, List.map_cons, runSchedule]

theorem execute_observation (store : Store) (start : Nat) (actions : List Action) :
    let result := execute store start actions
    (result.1.filterMap Event.operation, result.2) = run store (acceptedSchedule start actions) := by
  induction actions generalizing store start with
  | nil => rfl
  | cons action actions ih =>
    cases action with
    | blank =>
      rw [execute_cons]
      exact ih store (start + 1)
    | rejected reason =>
      rw [execute_cons]
      exact ih store (start + 1)
    | accepted command =>
      rw [execute_cons]
      change _ = (let (reply, next) := step store command
                  let (log, final) := run next (acceptedSchedule (start + 1) actions)
                  ((⟨start, command, reply⟩ : Servers.State.Op Command Reply) :: log, final))
      cases handled : step store command with
      | mk reply next =>
        simp only [dispatch, handled]
        exact congrArg (fun result : Observation => (⟨start, command, reply⟩ :: result.1, result.2))
          (ih next (start + 1))

private theorem execute_actions (store : Store) (start : Nat) (actions : List Action) :
    (execute store start actions).1.map Event.action = actions := by
  induction actions generalizing store start with
  | nil => rfl
  | cons action actions ih =>
    rw [execute_cons]
    cases action with
    | blank => simp [dispatch, Event.action, ih]
    | rejected reason => simp [dispatch, Event.action, ih]
    | accepted command =>
      cases handled : step store command
      simp [dispatch, handled, Event.action, ih]

theorem drive_eq_of_frames (store : Store) {bytes : Bytes} {actions : List Action}
    {remainder : Remainder} (h : Frames bytes actions remainder) :
    drive wireDecoder store bytes = ⟨(execute store 0 actions).1, (execute store 0 actions).2, remainder⟩ := by
  rw [drive, (scan_iff ..).mpr h]

theorem drive_spec (store : Store) (bytes : Bytes) :
    let result := drive wireDecoder store bytes
    Frames bytes (result.events.map Event.action) result.remainder ∧
      (result.events.filterMap Event.operation, result.store) =
        run store (acceptedSchedule 0 (result.events.map Event.action)) := by
  cases scanned : scan wireDecoder bytes with
  | mk actions remainder =>
    have frames := (scan_iff bytes actions remainder).mp scanned
    rw [drive_eq_of_frames store frames]
    dsimp only
    rw [execute_actions]
    exact ⟨frames, execute_observation store 0 actions⟩

end Silmaril.Proofs.Servers.Redis.Driver
