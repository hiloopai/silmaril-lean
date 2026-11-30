module

public import Silmaril.Formats.Parquet.Footer.ColumnOrder.Defs
import Silmaril.Formats.Parquet.Plain.Defs

/-! Signed INT32 row-group bounds from the original plaintext footer. -/

public section

namespace Silmaril.Formats.Parquet.Footer.Statistics.Int32

open ThriftCompact
open Traversal (Field Reader)
open ColumnOrder (Item field? readStructList)

structure Bounds where
  lower : Int32
  upper : Int32
  deriving DecidableEq, Repr

@[expose] def Bounds.Contains (bounds : Bounds) (value : Int32) : Prop :=
  bounds.lower.toInt ≤ value.toInt ∧ value.toInt ≤ bounds.upper.toInt

private def structFields (reader : Reader) (field : Field) : Option (List Field) := do
  guard (field.type = .payload .struct)
  let (fields, stop) ← (Traversal.readStruct reader field.start).toOption
  guard (stop = field.stop)
  pure fields

private def endpoint (reader : Reader) (fields : List Field) (id : Int) : Option Int32 := do
  let field ← (field? fields id).toOption.join
  guard (field.type = .payload .binary)
  let (bytes, stop) ← (readBinary reader.mode 4 reader.source field.start).toOption
  guard (stop = field.stop)
  match Plain.decodeInt32 1 bytes with
  | .ok [value] => some value
  | _ => none

private def checkNullCount (reader : Reader) (fields : List Field) (numRows : Int)
    (repetition : Option Repetition) : Option Unit := do
  let some field ← (field? fields 3).toOption | return ()
  guard (field.type = .payload .i64)
  let (count, stop) ← (readSigned .i64 reader.mode reader.source field.start).toOption
  guard (stop = field.stop ∧ 0 ≤ count ∧ count < numRows ∧
    (repetition = some .required → count = 0))

private def exactFlag (fields : List Field) (id : Int) : Option Unit := do
  let some field ← (field? fields id).toOption | return ()
  guard (field.type = .bool true ∧ field.start = field.stop)

private def groupBounds (reader : Reader) (leaf : SchemaElement) (column : Nat)
    (item : Item) (group : RowGroup) : Option Bounds := do
  let chunk ← group.columns[column]?
  guard (chunk.metadata.physicalType = .int32 ∧ chunk.metadata.pathInSchema = [leaf.name] ∧
    0 < group.numRows ∧ chunk.metadata.numValues = group.numRows)
  let columnsField ← (field? item.fields 1).toOption.join
  let columns ← (readStructList reader columnsField).toOption
  guard (columns.length = group.columns.length)
  let columnItem ← columns[column]?
  let metadataField ← (field? columnItem.fields 3).toOption.join
  let metadata ← structFields reader metadataField
  let statisticsField ← (field? metadata 12).toOption.join
  let statistics ← structFields reader statisticsField
  checkNullCount reader statistics group.numRows leaf.repetition
  exactFlag statistics 7
  exactFlag statistics 8
  let lower ← endpoint reader statistics 6
  let upper ← endpoint reader statistics 5
  guard (lower.toInt ≤ upper.toInt)
  pure ⟨lower, upper⟩

private def readBounds (limits : Footer.Limits) (snapshot : Snapshot.Checked) (column : Nat) :
    Option (Array (Option Bounds)) := do
  let leaf ← (ColumnOrder.readFlat limits snapshot column).toOption
  guard (leaf.leaf.physicalType = some .int32 ∧ leaf.order = some .typeOrder ∧
    !leaf.selection.leaf.item.fields.any (fun field => field.id == 6 || field.id == 10))
  let reader := leaf.selection.reader
  let (fields, stop) ← (Traversal.readStruct reader 0).toOption
  guard (stop = reader.source.length)
  let groupsField ← (field? fields 4).toOption.join
  let groups ← (readStructList reader groupsField).toOption
  let metadataGroups := snapshot.metadata.rowGroups
  guard (groups.length = metadataGroups.length)
  pure (List.zipWith (groupBounds reader leaf.leaf column) groups metadataGroups).toArray

/-- Inspect modern bounds at one flat leaf ordinal. An absent or ineligible
leaf yields an empty array. Otherwise there is one slot per original group,
with unusable bounds represented by `none`. Bounds are structurally checked
claims. Their containment of decoded values is a separate source property. -/
def read (limits : Footer.Limits) (snapshot : Snapshot.Checked) (column : Nat) :
    Array (Option Bounds) :=
  (readBounds limits snapshot column).getD #[]

end Silmaril.Formats.Parquet.Footer.Statistics.Int32
