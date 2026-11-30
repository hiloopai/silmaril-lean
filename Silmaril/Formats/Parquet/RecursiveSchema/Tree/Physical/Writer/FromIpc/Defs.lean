module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.Defs

/-! Strict recursive Binary IPC admission followed by canonical Physical Tree emission. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc

open Silmaril.Relational
open Arrow.RecursiveSchema.Stream.Events.ToIpc (schemaOfFor)
open Arrow.RecursiveSchema hiding Limits

@[expose] public section

abbrev Signature := Binary.Stream.Events.Signature
abbrev Selection := (source : Signature) → Scan.Projection source
abbrev SourceEvents := Σ source : Signature, Binary.Stream.Events.Trace source

structure Limits where
  ipc : Binary.Stream.Limits := {}
  parquet : Writer.Limits := {}

inductive Error where
  | openError (cause : Binary.Stream.Error)
  | terminal (cause : Binary.Stream.Error) (completed : List Binary.Rows.Observation)
  | closeError (cause : Binary.Stream.Error) (completed : List Binary.Rows.Observation)
  | closed (completed : List Binary.Rows.Observation)
  | writer (cause : Writer.Error)
  deriving Repr

mutual

def parquetValue : Binary.Rows.Value → Rows.Value
  | .boolean value => .leaf (.mixed (.boolean value))
  | .int32 word => .leaf (.mixed (.signed (.int32 word)))
  | .int64 word => .leaf (.mixed (.signed (.int64 word)))
  | .binary octets => .leaf (.byteArray (Bytes.ofList octets))
  | .struct fields => .struct (parquetCells fields [])
  | .list elements => .list (parquetCells elements [])
termination_by structural value => value

def parquetCells : (row : Binary.Rows.Row) → Rows.Row → Rows.Row
  | [], reversed => reversed.reverse
  | none :: rest, reversed => parquetCells rest (none :: reversed)
  | some value :: rest, reversed => parquetCells rest (some (parquetValue value) :: reversed)
termination_by structural row => row

end

def parquetObservation (batch : Binary.Rows.Observation) : Writer.Observation :=
  ⟨batch.rowCount, batch.rows.map (fun row => parquetCells row [])⟩

def writerInput (events : SourceEvents) (checksum : Bool) : Writer.Input :=
  ⟨schemaOfFor events.1,
    events.2.batches.map (parquetObservation ∘ Binary.Stream.Events.eraseBatch), checksum⟩

/-- Validate the complete IPC source before writer admission under any
positional selection. A source failure retains its exact selected prefix. -/
def convert (limits : Limits) (input : KBytes) (checksum : Bool := false)
    (selection : Selection := Scan.Projection.id) : Except Error Writer.Output :=
  match Binary.Stream.Events.readProjected limits.ipc input selection with
  | .error cause => .error (.openError cause)
  | .ok events =>
    let completed := fun (_ : Unit) => events.2.batches.map Binary.Stream.Events.eraseBatch
    match events.2.termination with
    | .eos => (Writer.emit limits.parquet (writerInput events checksum)).mapError .writer
    | .readError cause => .error (.terminal cause (completed ()))
    | .closeError cause => .error (.closeError cause (completed ()))
    | .closed => .error (.closed (completed ()))

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc
