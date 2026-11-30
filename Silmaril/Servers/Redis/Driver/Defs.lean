module

public import Silmaril.Servers.Redis.Defs
public import Silmaril.Servers.Redis.Wire.Defs
import Silmaril.Servers.Redis.Wire.Thms

@[expose] public section

namespace Silmaril.Servers.Redis.Driver

/-- A replaceable one-frame reader. Successful reads must return a shorter buffer. -/
structure Decoder where
  read : Bytes → Except Resp.FramingError (List Bytes × Bytes)
  progress : ∀ {bytes argv rest}, read bytes = .ok (argv, rest) → rest.length < bytes.length

def wireDecoder : Decoder := ⟨Wire.readFrame, by exact Wire.readFrame_progress⟩

inductive Action where
  | blank
  | accepted (command : Command)
  | rejected (reason : Syntax.Error)
  deriving DecidableEq, Repr

/-- Empty argv is the wire profile's no-op. Nonempty argv goes through the core parser. -/
def Action.ofArgv : List Bytes → Action
  | [] => .blank
  | word :: args =>
    match Syntax.parse (word :: args) with
    | .ok command => .accepted command
    | .error reason => .rejected reason

inductive Action.Matches : List Bytes → Action → Prop where
  | blank : Matches [] .blank
  | accepted {argv command} : Syntax.Parses argv command → Matches argv (.accepted command)
  | rejected {argv reason} : argv ≠ [] → Syntax.parse argv = .error reason →
      Matches argv (.rejected reason)

/-- The framing and argv judgments for one complete input frame. -/
def FramedAction (wire : Bytes) (action : Action) : Prop :=
  ∃ argv, Wire.Frame wire argv ∧ Action.Matches argv action

inductive Event where
  | blank
  | executed (op : State.Op Command Reply)
  | rejected (reason : Syntax.Error)
  deriving DecidableEq, Repr

def Event.action : Event → Action
  | .blank => .blank
  | .executed op => .accepted op.req
  | .rejected reason => .rejected reason

def Event.operation : Event → Option (State.Op Command Reply)
  | .executed op => some op
  | _ => none

/-- Allow only an accepted command to reach the atomic handler. -/
def dispatch (store : Store) (id : Nat) : Action → Event × Store
  | .blank => (.blank, store)
  | .accepted command =>
    let (reply, next) := step store command
    (.executed ⟨id, command, reply⟩, next)
  | .rejected reason => (.rejected reason, store)

abbrev FrameResult := Except (Resp.FramingError × Bytes) (Event × Bytes)

/-- Attempt one frame. Framing failure preserves the entire input buffer and store. -/
def driveFrame (decoder : Decoder) (store : Store) (id : Nat) (bytes : Bytes) :
    FrameResult × Store :=
  match decoder.read bytes with
  | .error reason => (.error (reason, bytes), store)
  | .ok (argv, rest) =>
    let (event, next) := dispatch store id (Action.ofArgv argv)
    (.ok (event, rest), next)

inductive Remainder where
  | drained
  | blocked (reason : Resp.FramingError) (bytes : Bytes)
  deriving DecidableEq, Repr

def Remainder.bytes : Remainder → Bytes
  | .drained => []
  | .blocked _ bytes => bytes

/-- Complete frames before exhaustion or the first framing failure. A rejected argv
still consumes a complete frame. -/
inductive Frames : Bytes → List Action → Remainder → Prop where
  | drained : Frames [] [] .drained
  | blocked {bytes reason} : bytes ≠ [] → Wire.readFrame bytes = .error reason →
      Frames bytes [] (.blocked reason bytes)
  | cons {wire rest action actions remainder} : FramedAction wire action →
      Frames rest actions remainder → Frames (wire ++ rest) (action :: actions) remainder

/-- Read the complete prefix of a finite buffer. Keep a blocked suffix byte for byte. -/
def scan (decoder : Decoder) (bytes : Bytes) : List Action × Remainder :=
  if bytes = [] then ([], .drained) else
    match _read : decoder.read bytes with
    | .error reason => ([], .blocked reason bytes)
    | .ok (argv, rest) =>
      let (actions, remainder) := scan decoder rest
      (Action.ofArgv argv :: actions, remainder)
termination_by bytes.length
decreasing_by exact decoder.progress _read

/-- Occurrence IDs count all complete frames, including blank and rejected frames. -/
def acceptedSchedule (start : Nat) (actions : List Action) : List (Nat × Command) :=
  (actions.zipIdx start).filterMap fun
    | (.accepted command, id) => some (id, command)
    | _ => none

/-- Interpret one event per complete frame in frame order. -/
def execute (store : Store) (start : Nat) (actions : List Action) : List Event × Store :=
  let schedule := (actions.zipIdx start).map fun (action, id) => (id, (id, action))
  let (log, final) := runSchedule (fun state (id, action) => dispatch state id action)
    store schedule
  (log.map State.Op.resp, final)

structure PipelineResult where
  events : List Event
  store : Store
  remainder : Remainder

/-- Execute the complete prefix of one finite byte buffer in the atomic model. -/
def drive (decoder : Decoder) (store : Store) (bytes : Bytes) : PipelineResult :=
  let (actions, remainder) := scan decoder bytes
  let (events, final) := execute store 0 actions
  ⟨events, final, remainder⟩

end Silmaril.Servers.Redis.Driver

end
