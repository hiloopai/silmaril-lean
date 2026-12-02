module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Defs
public import Silmaril.Formats.Arrow.Events.Defs

/-! Project already-expanded flat dictionary IPC observations to shared Arrow events. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events

open Silmaril.Relational

/-- Logical columns retain the field name and value kind. IPC index nullability
is a property of the physical field, since a live index can select a null value. -/
def label : MixedValueField → String × Arrow.FieldType
  | .plain field => (field.name, field.type)
  | .dictionary field kind _ => (field.name, kind)

def schema (fields : List MixedValueField) : Scan.Schema String Arrow.FieldType :=
  ⟨fields.length, fun i => label fields[i]⟩

/-- Reuse the typed IPC value tags for both plain and expanded columns. -/
abbrev Cell (_ : Arrow.FieldType) := Arrow.Value

def cells : ObservedColumn → Column
  | .plain values => values
  | .dictionary _ values => values.cells

/-- The dictionary IPC schema has positive width. Its physical batch retains
row count through its columns. The empty list has zero rows in this projection. -/
def rowCount (batch : Values.Batch) : Nat :=
  (batch.head?.map (fun column => (cells column).length)).getD 0

def Aligned (fields : List MixedValueField) (batch : Values.Batch) : Prop :=
  let rows := rowCount batch
  batch.length = fields.length ∧ ∀ column ∈ batch, (cells column).length = rows

instance (fields : List MixedValueField) (batch : Values.Batch) : Decidable (Aligned fields batch) :=
  let rows := rowCount batch
  inferInstanceAs (Decidable (batch.length = fields.length ∧
    ∀ column ∈ batch, (cells column).length = rows))

def batchOf (fields : List MixedValueField) (batch : Values.Batch) (aligned : Aligned fields batch) :
    Arrow.Events.Batch (schema fields) Cell :=
  let columns := batch.toArray
  have within (i : Fin (schema fields).width) : i.val < batch.length :=
    aligned.1.symm ▸ i.isLt
  ⟨rowCount batch, fun i => cells (columns[i.val]'(by simpa [columns] using within i)), by
    intro i
    simpa [columns] using aligned.2 _ (List.getElem_mem (l := batch) (within i))⟩

/-- A positional row oracle on the expanded IPC columns, independent of the
shared Events batch representation. -/
def expandedRows (batch : Values.Batch) : List Row :=
  List.ofFn fun row : Fin (rowCount batch) =>
    batch.map fun column => (cells column)[row.val]?.join

inductive Error (Cause : Type) where
  | opening (cause : Many.OpenError)
  | reading (ordinal offset : Nat) (cause : Cause)
  | unaligned (record : Nat)
  deriving DecidableEq, Repr

abbrev EventStream (Cause : Type) := Arrow.Events.EventStream String Cell (Error Cause)

variable {Cause : Type}

def termination : Option (Nat × Nat × Cause) → Arrow.Events.Termination (Error Cause)
  | none => .eos
  | some (ordinal, offset, cause) => .readError (.reading ordinal offset cause)

/-- Consume completed records in order. Reject a malformed public observation
at its record position, keeping all prior rows even in this case. -/
def records (fields : List MixedValueField) (stop : Option (Nat × Nat × Cause)) :
    Nat → List Values.Batch → Arrow.Events.Trace (schema fields) Cell (Error Cause)
  | _, [] => ⟨[], termination stop⟩
  | ordinal, batch :: rest =>
    if aligned : Aligned fields batch then
      let tail := records fields stop (ordinal + 1) rest
      ⟨batchOf fields batch aligned :: tail.batches, tail.termination⟩
    else ⟨[], .readError (.unaligned ordinal)⟩

/-- Supply the ordered records and retain the reader's physical failure
ordinal, absolute offset and cause. An opening refusal has no schema. -/
def ofRead {Trace : Type} (fields : Trace → List MixedValueField) (batches : Trace → List Values.Batch)
    (stop : Trace → Option (Nat × Nat × Cause)) (result : Except Many.OpenError Trace) : EventStream Cause :=
  (result.mapError Error.opening).map fun trace =>
    ⟨schema (fields trace), records (fields trace) (stop trace) 0 (batches trace)⟩

def appendRecord : Values.Delta.Event → Option Values.Batch
  | .append .. => none
  | .record batch => some batch

def replacementRecord : Values.Replacement.Event → Option Values.Batch
  | .dictionary .. => none
  | .record _ batch => some batch

def ofStrict (result : Except Many.OpenError Values.Trace) : EventStream Values.Error :=
  ofRead (·.fields) (·.batches) (fun trace => match trace.termination with
    | .eos _ => none
    | .failed ordinal offset cause => some (ordinal, offset, cause)) result

def ofAppend (result : Except Many.OpenError Values.Delta.Trace) : EventStream Values.Delta.Error :=
  ofRead (·.fields) (·.events.filterMap appendRecord) (fun trace => match trace.termination with
    | .eos _ => none
    | .failed ordinal offset cause => some (ordinal, offset, cause)) result

def replacementFailure : Values.Replacement.Termination → Option (Nat × Nat × Values.Replacement.Error)
  | .eos _ => none
  | .failed ordinal offset cause => some (ordinal, offset, cause)

def ofReplacement (result : Except Many.OpenError Values.Replacement.Trace) :
    EventStream Values.Replacement.Error :=
  ofRead (·.fields) (·.events.filterMap replacementRecord) (replacementFailure ∘ (·.termination)) result

def ofLz4 (result : Except Many.OpenError Values.Lz4.Trace) : EventStream Values.Lz4.Error :=
  ofRead (·.fields) (·.batches) (fun trace => match trace.termination with
    | .eos _ => none
    | .failed ordinal offset cause => some (ordinal, offset, cause)) result

def ofZstd (result : Except Many.OpenError Values.Zstd.Trace) : EventStream Values.Zstd.Error :=
  ofRead (·.fields) (·.batches) (fun trace => match trace.termination with
    | .eos _ => none
    | .failed ordinal offset cause => some (ordinal, offset, cause)) result

def ofCompressedAppend (result : Except Many.OpenError (Values.Compressed.Delta.Trace Cause)) :
    EventStream (Values.Compressed.Delta.Error Cause) :=
  ofRead (·.fields) (·.events.filterMap appendRecord) (fun trace => match trace.termination with
    | .eos _ => none
    | .failed ordinal offset cause => some (ordinal, offset, cause)) result

def ofCompressedReplacement (result : Except Many.OpenError (Values.Compressed.Replacement.Trace Cause)) :
    EventStream (Values.Compressed.Replacement.Error Cause) :=
  ofRead (·.fields) (·.events.filterMap replacementRecord) (fun trace => match trace.termination with
    | .eos _ => none
    | .failed ordinal offset cause => some (ordinal, offset, cause)) result

/-- Observe the shared table in the same tagged positional row representation
as the IPC expansion. -/
def tableRows (table : Scan.Observation String Cell) : List Row :=
  table.schema.eraseTable (fun _ value => value) table.rows

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events
