module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Import.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Events.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Import.Thms

/-! Strict mixed Arrow V5 IPC admission followed by checked native
Parquet Tree emission. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc

open Silmaril.Relational
open Arrow.RecursiveSchema (LogicalKind)
open Arrow.RecursiveSchema.Batch.Rows (Observation)
open Arrow.RecursiveSchema.Stream (Completed Trace TraceWire)
open Arrow.RecursiveSchema.Stream.Events (Signature signature ofTrace projectTrace eraseBatch)
open Arrow.RecursiveSchema.Stream.Events.ToIpc (schemaOfFor)
open Arrow.RecursiveSchema.Stream.Import (admitFor)
open Tree.Rows.Events (projectObservation)

@[expose] public section

abbrev Selection := (source : Signature LogicalKind) → Scan.Projection source

structure Limits where
  ipc : Arrow.RecursiveSchema.Batch.Limits := {}
  parquet : Writer.Limits := {}

inductive Error where
  | openError (original : Arrow.RecursiveSchema.Error)
  | terminal (original : Trace LogicalKind) (completed : List Observation)
  | writer (original : Writer.Error)
  deriving Repr

def selected (selection : Selection) (source : Trace LogicalKind) :
    Scan.Projection (signature source.schema.fields) :=
  selection (signature source.schema.fields)

def projectedBatches {ipc : Arrow.RecursiveSchema.Batch.Limits} {input : KBytes}
    (source : Trace LogicalKind) (wire : TraceWire ipc input source) (selection : Selection) :
    List Observation :=
  (projectTrace (selected selection source) (ofTrace source wire)).batches.map eraseBatch

def writerInput {ipc : Arrow.RecursiveSchema.Batch.Limits} {input : KBytes}
    (source : Trace LogicalKind) (wire : TraceWire ipc input source)
    (selection : Selection) (checksum : Bool) : Writer.Input :=
  ⟨schemaOfFor (selected selection source).schema, projectedBatches source wire selection, checksum⟩

/-- All source frames and the terminal envelope are checked before target
admission. An original terminal failure retains its selected complete batches. -/
def convert (limits : Limits) (input : KBytes) (checksum : Bool := false)
    (selection : Selection := Scan.Projection.id) : Except Error Writer.Output :=
  match admitted : admitFor LogicalKind limits.ipc input with
  | .error (.openError cause) => .error (.openError cause)
  | .error (.terminal source) =>
    let wire : TraceWire limits.ipc input source := by
      exact (Arrow.RecursiveSchema.Stream.Import.admitFor_terminal_wire admitted).wire
    .error (.terminal source (projectedBatches source wire selection))
  | .ok source =>
    let wire : TraceWire limits.ipc input source := by
      exact (Arrow.RecursiveSchema.Stream.Import.admitFor_wire admitted).wire
    (Writer.emit limits.parquet (writerInput source wire selection checksum)).mapError .writer

abbrev SourceWire := Arrow.RecursiveSchema.Stream.Import.SourceWire (K := LogicalKind)

structure TerminalWire (ipc : Arrow.RecursiveSchema.Batch.Limits) (input : KBytes)
    (selection : Selection) (source : Trace LogicalKind) (completed : List Observation) : Prop where
  original : Arrow.RecursiveSchema.Stream.Import.TerminalWire ipc input source
  completedExact : completed = source.batches.map
    (projectObservation (selected selection source) ∘ Completed.observed)

structure Readback (limits : Limits) (input : KBytes) (checksum : Bool)
    (selection : Selection) (output : Writer.Output) : Prop where
  original : ∃ (source : Trace LogicalKind) (original : SourceWire limits.ipc input source) (groups : List Writer.WrittenGroup),
    let requested := writerInput source original.wire selection checksum
    Writer.emit limits.parquet requested = .ok output ∧
    Writer.Construction limits.parquet requested output groups ∧
    Writer.Readback limits.parquet requested output groups

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc
