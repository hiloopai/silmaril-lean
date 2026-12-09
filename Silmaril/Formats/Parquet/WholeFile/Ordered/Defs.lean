module

public import Silmaril.Formats.Parquet.WholeFile.Defs

/-! An ordered whole-file relation over any number of flat PLAIN leaves.

The observed schema is the file's complete flat leaf list, in footer order.
Each position may be an INT32 or a BYTE_ARRAY leaf, required or optional, so
the width and order are no longer fixed to `[INT32, BYTE_ARRAY]`.

A derivation binds schema position `i` to footer leaf `i`, so there is no
projection, reordering or omitted leaf. For every footer row group and every
leaf it keeps the original chunk and page evidence (`FlatColumn.ColumnWire`).
The columns of a group are aligned to the group's footer row count, and the
observed rows are the groups' rows in footer order.

The page profile is unchanged: uncompressed codec-0 PLAIN data pages decoded
by the existing INT32 and BYTE_ARRAY callbacks. It is not unrestricted
Parquet validity. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile

def Kind.physical : Kind → Footer.PhysicalType
  | .int32 _ => .int32
  | .byteArray _ => .byteArray

def Kind.layout : Kind → FlatColumn.Layout
  | .int32 layout => layout
  | .byteArray layout => layout

namespace Ordered

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.Int32ByteArrayGroup

/-- The exact footer leaf demanded by a schema position. -/
def selection (column : String × Kind) : FlatColumn.Selection :=
  ⟨column.1, column.2.physical, column.2.layout⟩

/-- Original chunk and page evidence for one leaf in one row group, decoded by
the PLAIN callback for the position's kind. -/
def ColumnWire {snapshot : Snapshot.Checked} (limits : Limits) (index : Nat)
    (group : Footer.RowGroup) :
    (column : String × Kind) → FlatColumn.Binding snapshot (selection column) →
      List (Option (Value column.2)) → Prop
  | (_, .int32 layout), binding, slots =>
    FlatColumn.ColumnWire binding limits.column (decodeInt32 limits layout) index group slots
  | (_, .byteArray layout), binding, slots =>
    FlatColumn.ColumnWire binding limits.column (decodeByteArray limits layout) index group slots

/-- A whole-file derivation for `table` from exactly `bytes`. -/
structure Derivation (limits : Limits) (bytes : Silmaril.Formats.Bytes)
    (table : Scan.Observation String Value) where
  snapshot : Snapshot.Checked
  checked : Snapshot.check (Failure := Unit) limits.snapshot bytes = .ok snapshot
  root : Footer.SchemaElement
  leaves : List Footer.SchemaElement
  shape : snapshot.metadata.schema = root :: leaves
  /-- The root has exactly the listed leaves as children. -/
  flat : root.numChildren = some (leaves.length : Int)
  /-- Every footer leaf is observed: no extra or missing leaf. -/
  coverage : leaves.length = table.schema.width
  bindings : (i : Fin table.schema.width) → FlatColumn.Binding snapshot (selection (table.schema.kind i))
  /-- Position `i` is footer leaf `i`: no projection or reordering. -/
  positions : ∀ i, (bindings i).columnOrdinal = i
  groups : List (Scan.Columns table.schema Value)
  groupCount : groups.length = snapshot.groupCount
  /-- Every leaf of every footer group has its own source-bound extent, and the
  aligned columns have the group's footer row count. -/
  groupWire : ∀ (index : Nat) (bound : index < groups.length), ∃ group,
    snapshot.groupAt index = some group ∧ groups[index].rowCount = group.numRows.toNat ∧
    ∀ i, ColumnWire limits index group (table.schema.kind i) (bindings i) (groups[index].values i)
  /-- Rows are the groups' rows in footer order, each group in slot order. -/
  rows : table.rows = (groups.map AlignedColumns.toRows).flatten

/-- The ordered flat PLAIN profile over any number of INT32 and BYTE_ARRAY leaves. -/
def valid : FormatRelation (Scan.Observation String Value) :=
  fun bytes table => ∃ limits, Nonempty (Derivation limits bytes table)

end Ordered

end Silmaril.Formats.Parquet.WholeFile
