module

public import Silmaril.Servers.Redis.Driver.Defs
import Silmaril.Proofs.Servers.Redis.Driver.Bridge

public section

namespace Silmaril.Servers.Redis.Driver

/-- Classifying argv preserves the core parser's grammar and its exact rejection. -/
theorem Action.ofArgv_iff (argv : List Bytes) (action : Action) :
    Action.ofArgv argv = action ↔ Action.Matches argv action :=
  Proofs.Servers.Redis.Driver.ofArgv_iff argv action

/-- A complete single-frame result consumes precisely one framed action and has
exactly that action's dispatch event and store. -/
theorem driveFrame_complete_iff (store : Store) (id : Nat) (bytes : Bytes)
    (event : Event) (rest : Bytes) (next : Store) :
    driveFrame wireDecoder store id bytes = (.ok (event, rest), next) ↔
      ∃ wire action, FramedAction wire action ∧ bytes = wire ++ rest ∧
        dispatch store id action = (event, next) :=
  Proofs.Servers.Redis.Driver.driveFrame_complete_iff store id bytes event rest next

/-- An argv rejection consumes its frame with the store unchanged. -/
theorem driveFrame_rejected (store : Store) (id : Nat) (rest : Bytes) {wire : Bytes}
    {reason : Syntax.Error} (h : FramedAction wire (.rejected reason)) :
    driveFrame wireDecoder store id (wire ++ rest) = (.ok (.rejected reason, rest), store) :=
  (driveFrame_complete_iff ..).mpr ⟨wire, .rejected reason, h, rfl, rfl⟩

/-- Both framing failures preserve the input buffer and the store. -/
theorem driveFrame_blocked (store : Store) (id : Nat) {bytes : Bytes}
    {reason : Resp.FramingError} (h : Wire.readFrame bytes = .error reason) :
    driveFrame wireDecoder store id bytes = (.error (reason, bytes), store) :=
  Proofs.Servers.Redis.Driver.driveFrame_blocked store id h

/-- The scanner recognizes exactly the complete frames before the terminal boundary. -/
theorem scan_iff (bytes : Bytes) (actions : List Action) (remainder : Remainder) :
    scan wireDecoder bytes = (actions, remainder) ↔ Frames bytes actions remainder :=
  Proofs.Servers.Redis.Driver.scan_iff bytes actions remainder

/-- The consumed prefix is the concatenation of the grammatical frames in action order. -/
theorem Frames.split {bytes : Bytes} {actions : List Action} {remainder : Remainder}
    (h : Frames bytes actions remainder) :
    ∃ wires, List.Forall₂ FramedAction wires actions ∧ bytes = wires.flatten ++ remainder.bytes :=
  Proofs.Servers.Redis.Driver.frames_split h

/-- The projected event log and final store are exactly the atomic run on the
accepted schedule, including execution errors and original occurrence IDs. -/
theorem execute_observation (store : Store) (start : Nat) (actions : List Action) :
    let result := execute store start actions
    (result.1.filterMap Event.operation, result.2) = run store (acceptedSchedule start actions) :=
  Proofs.Servers.Redis.Driver.execute_observation store start actions

/-- A frame derivation determines all events, the final store, and the retained suffix. -/
theorem drive_eq_of_frames (store : Store) {bytes : Bytes} {actions : List Action}
    {remainder : Remainder} (h : Frames bytes actions remainder) :
    drive wireDecoder store bytes = ⟨(execute store 0 actions).1, (execute store 0 actions).2, remainder⟩ :=
  Proofs.Servers.Redis.Driver.drive_eq_of_frames store h

/-- The event order determines a frame derivation, and the operation log and store
project to the corresponding atomic run. -/
theorem drive_spec (store : Store) (bytes : Bytes) :
    let result := drive wireDecoder store bytes
    Frames bytes (result.events.map Event.action) result.remainder ∧
      (result.events.filterMap Event.operation, result.store) =
        run store (acceptedSchedule 0 (result.events.map Event.action)) :=
  Proofs.Servers.Redis.Driver.drive_spec store bytes

end Silmaril.Servers.Redis.Driver
