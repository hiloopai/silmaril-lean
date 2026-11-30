module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Defs
public import Silmaril.Formats.Parquet.MixedV1Writer.FromIpc.WithTimestamp.Defs

/-! Materialized SQLite Int32 and UTF-8 TEXT through annotated flat Parquet. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet

open Silmaril.SQLite.Relational
open Silmaril.Formats.Arrow.MixedFlat.Timestamp (Field Batch Column)
open Silmaril.Formats.Parquet

inductive WriteError where
  | rowLimit (maximum actual : Nat)
  | result (cause : Utf8.Error)
  | writer (cause : MixedV1Writer.FromIpc.WithTimestamp.Error)
  deriving DecidableEq, Repr

inductive ReadError where
  | parquet (cause : FlatProjection.Events.Error)
  | schemaMismatch
  | closed
  | batchShape (group : Nat)
  | result (cause : Utf8.Error)
  deriving DecidableEq, Repr

structure Readback (descriptor : Descriptor) where
  table : Table descriptor
  rows : List (List SqlValue)

def fields (descriptor : Descriptor) : List Field :=
  let ordered := descriptor.arrange
    ⟨descriptor.integer.1, descriptor.integer.2, .int32⟩
    ⟨descriptor.text.1, descriptor.text.2, .utf8⟩
  [ordered.1, ordered.2]

def batch (descriptor : Descriptor) (pairs : List Pair) : Batch :=
  let columns := descriptor.arrange (Column.int32 (pairs.map Prod.fst)) (Column.utf8 (pairs.map Prod.snd))
  ⟨pairs.length, [columns.1, columns.2]⟩

def prepareRows (descriptor : Descriptor) (source : List (List SqlValue)) : Except Utf8.Error (List Pair) :=
  source.zipIdx.mapM fun (row, index) => (encodeRow descriptor row).mapError (.row index)

/-- Emit one complete uncompressed PLAIN V1 group, including for an empty
result. The checked writer emits both STRING and legacy UTF8 annotations. -/
def encode (limits : FlatProjection.Events.Limits) (descriptor : Descriptor) (source : List (List SqlValue)) :
    Except WriteError Silmaril.Formats.Bytes :=
  if source.length > limits.primitive.maxFileRows then
    .error (.rowLimit limits.primitive.maxFileRows source.length)
  else do
    let pairs ← (prepareRows descriptor source).mapError .result
    (MixedV1Writer.FromIpc.WithTimestamp.emit { readback := limits }
      ⟨fields descriptor, [batch descriptor pairs]⟩).mapError .writer

/-- Check the exact two-leaf descriptor, then exhaust the same snapshot in
footer order. The TEXT branch requires a STRING annotation and validates the
complete payload of every present slot. -/
def readStream (limits : FlatProjection.Events.Limits) (descriptor : Descriptor)
    (wire : Silmaril.Formats.Bytes) :
    Except ReadError Silmaril.Formats.Arrow.MixedFlat.Timestamp.Stream := do
  let projection ← (FlatProjection.Events.openFile limits wire #[0, 1]).mapError .parquet
  if projection.snapshot.metadata.schema.length ≠ 3 ∨
      FlatProjection.Events.ToIpc.fields projection.schema ≠ fields descriptor then .error .schemaMismatch
  else
    let trace := projection.trace limits
    match trace.termination with
    | .eos => .ok (FlatProjection.Events.ToIpc.observation trace)
    | .readError cause | .closeError cause => .error (.parquet cause)
    | .closed => .error .closed

def readBatch (descriptor : Descriptor) (input : Batch) : Option (Table descriptor) := do
  let [first, second] := input.columns | none
  let columns := descriptor.arrange first second
  let .int32 integers := columns.1 | none
  let .utf8 texts := columns.2 | none
  if integers.length = input.rowCount && texts.length = input.rowCount then
    some ((integers.zip texts).map descriptor.row)
  else none

/-- Flatten groups after complete admission and recover the exact typed table
and SQLite storage values. -/
def decode (limits : FlatProjection.Events.Limits) (descriptor : Descriptor) (wire : Silmaril.Formats.Bytes) :
    Except ReadError (Readback descriptor) := do
  let observed ← readStream limits descriptor wire
  let groups ← observed.batches.zipIdx.mapM fun (input, group) =>
    match readBatch descriptor input with
    | some rows => .ok rows
    | none => .error (.batchShape group)
  let table := groups.flatten
  (fromTable descriptor table).mapError ReadError.result |>.map (Readback.mk table)

end Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet
