module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.Defs

/-! Common Arrow Events for logical UTF-8 and signed Int32 from two checked readers. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.Logical

open Silmaril.Relational

open Arrow.Dictionary.Stream.Mixed

abbrev Schema := Scan.Schema String Arrow.FieldType
abbrev ParquetSchema := Scan.Schema String FlatProjection.Events.Kind

inductive Error (Cause : Type) where
  | ipc (cause : Values.Events.Error Cause)
  | parquet (cause : FlatProjection.Events.Error)
  | timestamp (position : Nat)
  deriving DecidableEq, Repr

abbrev Stream (Cause : Type) := Arrow.Events.EventStream String Values.Events.Cell (Error Cause)

def mapTermination {E F : Type} (f : E → F) : Arrow.Events.Termination E → Arrow.Events.Termination F
  | .eos => .eos
  | .closed => .closed
  | .readError cause => .readError (f cause)
  | .closeError cause => .closeError (f cause)

variable {Cause : Type}

/-- Preserve the IPC schema, batches and outcome with a source-qualified error. -/
def ofIpc (source : Values.Events.EventStream Cause) : Stream Cause :=
  (source.mapError Error.ipc).map fun ⟨schema, trace⟩ =>
    ⟨schema, ⟨trace.batches, mapTermination Error.ipc trace.termination⟩⟩

/-- A checked positional conversion from a native Parquet kind into its common
logical kind and exact tagged value. -/
abbrev Binding (source : ParquetSchema) :=
  (i : Fin source.width) → Arrow.FieldType × (FlatProjection.Events.Cell (source.kind i).2 → Arrow.Value)

def bindKind : (kind : FlatProjection.Events.Kind) →
    Option (Arrow.FieldType × (FlatProjection.Events.Cell kind → Arrow.Value))
  | .int32 _ => some (.int32, Arrow.Value.int32)
  | .utf8 _ => some (.utf8, Arrow.Value.utf8)
  | .timestamp _ => none

/-- Check every selected Parquet field in order, including on an empty trace. -/
def bind (source : ParquetSchema) : Except Nat (Binding source) :=
  FlatProjection.Events.sequence fun i =>
    match bindKind (source.kind i).2 with
    | some column => .ok column
    | none => .error i.val

def Binding.schema {source : ParquetSchema} (binding : Binding source) : Schema :=
  ⟨source.width, fun i => ((source.kind i).1, (binding i).1)⟩

def Binding.row {source : ParquetSchema} (binding : Binding source)
    (row : Scan.Row source FlatProjection.Events.Cell) : Scan.Row binding.schema Values.Events.Cell :=
  fun i => (row i).map (binding i).2

def Binding.batch {source : ParquetSchema} (binding : Binding source)
    (batch : Scan.Columns source FlatProjection.Events.Cell) : Scan.Columns binding.schema Values.Events.Cell :=
  ⟨batch.rowCount, fun i => (batch.values i).map (Option.map (binding i).2),
    fun i => (List.length_map _).trans (batch.length_eq i)⟩

/-- Normalize Parquet field labels and tag present values. Parquet origins
and nullability stay on the checked input. Every original batch and outcome
passes through once the selected schema is admitted. -/
def ofParquet (source : Arrow.Events.EventStream String FlatProjection.Events.Cell
    FlatProjection.Events.Error) : Stream Cause :=
  match source with
  | .error cause => .error (.parquet cause)
  | .ok ⟨schema, trace⟩ =>
    match bind schema with
    | .error position => .error (.timestamp position)
    | .ok binding =>
      .ok ⟨binding.schema, ⟨trace.batches.map binding.batch, mapTermination Error.parquet trace.termination⟩⟩

/-- Use the native checked Parquet reader on the caller's ordered leaf ordinals,
then admit the resulting Events schema into the common UTF-8/Int32 comparison. -/
def readParquet (limits : FlatProjection.Events.Limits) (input : Bytes)
    (ordinals : Array Nat) : Stream Cause :=
  ofParquet (FlatProjection.Events.readAll limits input ordinals)

/-- An ordered selection of checked positions using the shared logical scan.
Repetitions and width zero follow the shared Projection interface. -/
def project (source : Stream Cause) (selection : (schema : Schema) → Scan.Projection schema) :
    Stream Cause :=
  source.scan selection (fun _ _ => some true)

/-- An equality-checkable view of the shared collector. It enumerates schema
labels in order and uses the row representation of the typed IPC expansion. -/
def collectRows (source : Stream Cause) :
    Except (Error Cause) (List (String × Arrow.FieldType) × List Arrow.Row × Arrow.Events.Termination (Error Cause)) :=
  source.collect.map fun observed =>
    (List.ofFn observed.table.schema.kind, Values.Events.tableRows observed.table, observed.termination)

end Silmaril.Formats.Parquet.FlatProjection.Events.Logical
