module

public import Silmaril.Formats.Sqlite.ResultInterop.Defs
public import Silmaril.Formats.Parquet.MixedV1Writer.FromIpc.Defs
public import Silmaril.Formats.Relational.NamedTable.MixedIpc.FromParquet.Defs

/-! Materialized SQLite results at the checked mixed Parquet file boundary. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Parquet

open Silmaril.Relational Silmaril.SQLite.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.MixedV1Writer.FromIpc (field physicalOrder prepareOrdered)
open Silmaril.Formats.Relational.NamedTable.MixedIpc (Descriptor Cell)

structure WriteLimits where
  readback : Int32ByteArrayGroup.File.Limits
  intPage : PlainV1Writer.Limits
  bytePage : PlainByteArrayV1Writer.Limits

/-- Share file, footer and row admission with the decoder. Export emits one group. -/
def WriteLimits.writer (limits : WriteLimits) : MixedV1Writer.Multi.Limits :=
  ⟨⟨limits.readback.group.maxFileBytes, limits.readback.group.snapshot.footer,
    limits.intPage, limits.bytePage, limits.readback.group⟩, 1, limits.readback.maxFileRows⟩

inductive WriteError where
  | rowLimit (maximum actual : Nat)
  | result (cause : ResultInterop.Error)
  | plan (cause : MixedV1Writer.FromIpc.PlanError)
  | writer (cause : MixedV1Writer.Multi.Error)
  deriving DecidableEq, Repr

inductive ReadError where
  | parquet (cause : Int32ByteArrayGroup.File.Error)
  | schemaMismatch
  | result (cause : ResultInterop.Error)
  deriving DecidableEq, Repr

structure Readback (descriptor : Descriptor) where
  table : Scan.Table descriptor.schema Cell
  rows : List (List SqlValue)

def fieldNames (descriptor : Descriptor) : List String :=
  (physicalOrder descriptor).columns descriptor.integer.1 descriptor.binary.1

/-- Use the mixed table's ordered writer plan directly. Even an empty result
writes one explicit group. The output is a complete uncompressed PLAIN V1 file. -/
def encode (limits : WriteLimits) (descriptor : Descriptor) (source : List (List SqlValue)) :
    Except WriteError Silmaril.Formats.Bytes :=
  if source.length > limits.readback.maxFileRows then
    .error (.rowLimit limits.readback.maxFileRows source.length)
  else do
    let table ← (ResultInterop.toTable descriptor source).mapError .result
    let pairs := table.map (Relational.NamedTable.MixedIpc.Export.rowPair descriptor)
    let plan ← (prepareOrdered ⟨descriptor, [pairs]⟩).mapError .plan
    (MixedV1Writer.Multi.emitOrdered (physicalOrder descriptor) limits.writer plan).mapError
      WriteError.writer |>.map (·.bytes)

/-- Open the actual bytes with both exact typed bindings. Require precisely the
projected leaf names in the supplied order, then exhaust every footer ordinal. -/
def readGroups (limits : Int32ByteArrayGroup.File.Limits) (descriptor : Descriptor)
    (wire : Silmaril.Formats.Bytes) : Except ReadError (List (List Int32ByteArrayGroup.Row)) := do
  let checked ← (Int32ByteArrayGroup.File.openFile limits wire (field descriptor.integer)
    (field descriptor.binary)).mapError .parquet
  let snapshot := checked.projection.snapshot
  if (snapshot.metadata.schema.map Footer.SchemaElement.name).tail = fieldNames descriptor then
    (List.range snapshot.groupCount).mapM fun index =>
      (checked.projection.readGroup limits.group index).mapError (.parquet ∘ .groupFailure index)
  else .error .schemaMismatch

/-- Recover the typed table and SQLite storage rows after complete file admission.
Flattening discards only row-group boundaries. -/
def decode (limits : Int32ByteArrayGroup.File.Limits) (descriptor : Descriptor)
    (wire : Silmaril.Formats.Bytes) : Except ReadError (Readback descriptor) := do
  let groups ← readGroups limits descriptor wire
  let table := (groups.flatMap Relational.NamedTable.MixedIpc.FromParquet.groupPairs).map descriptor.row
  (ResultInterop.fromTable descriptor table).mapError ReadError.result |>.map (Readback.mk table)

end Silmaril.Formats.Sqlite.ResultInterop.Parquet
