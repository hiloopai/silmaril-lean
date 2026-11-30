module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.Defs

/-! Strict recursive Binary IPC from checked Physical Tree row groups. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc

open Silmaril.Relational
open Arrow.RecursiveSchema
open Arrow.RecursiveSchema.Stream.Events.ToIpc (schemaOfFor)

@[expose] public section

mutual

def ipcValue : Rows.Value → Arrow.RecursiveSchema.Binary.Rows.Value
  | .leaf (.byteArray bytes) => .binary bytes.toList
  | .leaf (.mixed (.boolean value)) => .boolean value
  | .leaf (.mixed (.signed (.int32 word))) => .int32 word
  | .leaf (.mixed (.signed (.int64 word))) => .int64 word
  | .struct fields => .struct (ipcRow fields)
  | .list elements => .list (ipcRow elements)
termination_by structural value => value

def ipcRow : Rows.Row → Arrow.RecursiveSchema.Binary.Rows.Row
  | [] => []
  | none :: rest => none :: ipcRow rest
  | some value :: rest => some (ipcValue value) :: ipcRow rest
termination_by structural row => row

end

def ipcObservation (batch : Rows.Observation) : Binary.Stream.Writer.Observation :=
  ⟨batch.rowCount, batch.rows.map ipcRow⟩

inductive Error where
  | openError (cause : Events.Error)
  | readError (cause : Events.Error) (completed : List Binary.Rows.Observation)
  | closeError (cause : Events.Error) (completed : List Binary.Rows.Observation)
  | closed (completed : List Binary.Rows.Observation)
  | writer (cause : Binary.Stream.Writer.Error)
  deriving Repr

/-- Validate the original Parquet source and select its positional view
before admitting a stream under the target IPC limits. -/
def convert (schemaLimits : Snapshot.Limits) (limits : Limits) (ipc : Binary.Stream.Limits) (input : Bytes)
    (selection : (source : Signature) → Scan.Projection source := Scan.Projection.id) :
    Except Error KBytes :=
  match readProjected schemaLimits limits input selection with
  | .error cause => .error (.openError cause)
  | .ok ⟨source, trace⟩ =>
    let batches := trace.batches.map (ipcObservation ∘ eraseBatch)
    match trace.termination with
    | .eos => (Binary.Stream.Writer.emit ipc (schemaOfFor source) batches).mapError .writer
    | .readError cause => .error (.readError cause batches)
    | .closeError cause => .error (.closeError cause batches)
    | .closed => .error (.closed batches)

structure Completed (schemaLimits : Snapshot.Limits) (limits : Limits) (input : Bytes)
    (selection : (source : Signature) → Scan.Projection source)
    (events : Σ source : Signature, Trace source) : Prop where
  selected : ProjectedWire schemaLimits limits input selection events
  terminal : events.2.termination = .eos

structure Readback (schemaLimits : Snapshot.Limits) (limits : Limits) (ipc : Binary.Stream.Limits)
    (input : Bytes) (selection : (source : Signature) → Scan.Projection source) (wire : KBytes) : Prop where
  original : ∃ events,
    readProjected schemaLimits limits input selection = .ok events ∧
    Completed schemaLimits limits input selection events ∧
    Binary.Stream.Writer.Readback ipc (schemaOfFor events.1) (events.2.batches.map (ipcObservation ∘ eraseBatch)) wire

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc
