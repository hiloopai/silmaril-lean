module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Defs
public import Silmaril.Formats.Parquet.FlatScan.Snappy.Defs

/-! The ordered flat PLAIN relation with per-chunk uncompressed or raw Snappy codecs.

This extends `WholeFile.Ordered.valid` without changing it. Each chunk, for
every footer row group and every leaf, is read under the codec its own footer
metadata declares: codec 0 (uncompressed) or codec 1 (raw Snappy). Different
leaves and different groups may use different codecs. The chunk evidence is
`FlatColumn.ColumnWireWith` for that codec, which records `metadata.codec`, the
exact chunk span and frames, and each page's checksum status and callback
result. INT32 Snappy pages use the existing `FlatScan.Snappy.decodePage`.
BYTE_ARRAY pages use the existing PLAIN callback, which applies the footer
codec. Every other codec is outside this relation. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.Int32ByteArrayGroup

inductive ChunkCodec where
  | uncompressed
  | snappy
  deriving DecidableEq, Repr

def ChunkCodec.profile : ChunkCodec → FlatColumn.CodecProfile
  | .uncompressed => .uncompressed
  | .snappy => .snappy

/-- The supported footer codec ids: 0 and 1. -/
def ChunkCodec.ofId? (id : Int) : Option ChunkCodec :=
  if id = Payload.Codec.uncompressed.id then some .uncompressed
  else if id = Payload.Codec.snappy.id then some .snappy
  else none

/-- The PLAIN INT32 page callback for a codec. The uncompressed case is the
existing `Int32ByteArrayGroup.decodeInt32`. -/
def decodeInt32 (limits : Limits) (layout : FlatColumn.Layout) :
    ChunkCodec → FlatColumn.DecodePage Int32 FlatScan.AdapterError
  | .uncompressed => Int32ByteArrayGroup.decodeInt32 limits layout
  | .snappy =>
    let flatLayout := match layout with
      | .required => FlatPage.Layout.required
      | .optional => FlatPage.Layout.optional
    let scalar : Plain.ByteArray.File.Limits :=
      { column := limits.column, maxValueBytes := limits.maxValueBytes }
    fun leaf _ header body =>
      FlatScan.Snappy.decodePage scalar.scalar ⟨leaf.name, flatLayout⟩ header body

/-- Chunk evidence under one codec, including each page's checksum status. -/
def CodecWire {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection} {α ε : Type}
    (codec : ChunkCodec) (binding : FlatColumn.Binding snapshot selection) (limits : Limits)
    (decode : FlatColumn.DecodePage α ε) (index : Nat) (group : Footer.RowGroup)
    (slots : List (Option α)) : Prop :=
  FlatColumn.ColumnWireWith codec.profile binding limits.column
    (FlatColumn.CheckedCallbackWire codec.profile limits.column decode binding.leaf) index group slots

/-- One leaf in one row group, read under the codec its footer declares. -/
def ColumnWire {snapshot : Snapshot.Checked} (limits : Limits) (index : Nat)
    (group : Footer.RowGroup) :
    (column : String × Kind) → FlatColumn.Binding snapshot (Ordered.selection column) →
      List (Option (Value column.2)) → Prop
  | (_, .int32 layout), binding, slots =>
    ∃ codec, CodecWire codec binding limits (decodeInt32 limits layout codec) index group slots
  | (_, .byteArray layout), binding, slots =>
    ∃ codec, CodecWire codec binding limits (decodeByteArray limits layout) index group slots

/-- As `Ordered.Derivation`, with per-chunk codec evidence. -/
structure Derivation (limits : Limits) (bytes : Silmaril.Formats.Bytes)
    (table : Scan.Observation String Value) where
  snapshot : Snapshot.Checked
  checked : Snapshot.check (Failure := Unit) limits.snapshot bytes = .ok snapshot
  root : Footer.SchemaElement
  leaves : List Footer.SchemaElement
  shape : snapshot.metadata.schema = root :: leaves
  flat : root.numChildren = some (leaves.length : Int)
  coverage : leaves.length = table.schema.width
  bindings : (i : Fin table.schema.width) →
    FlatColumn.Binding snapshot (Ordered.selection (table.schema.kind i))
  positions : ∀ i, (bindings i).columnOrdinal = i
  groups : List (Scan.Columns table.schema Value)
  groupCount : groups.length = snapshot.groupCount
  groupWire : ∀ (index : Nat) (bound : index < groups.length), ∃ group,
    snapshot.groupAt index = some group ∧ groups[index].rowCount = group.numRows.toNat ∧
    ∀ i, ColumnWire limits index group (table.schema.kind i) (bindings i) (groups[index].values i)
  rows : table.rows = (groups.map AlignedColumns.toRows).flatten

/-- Ordered flat PLAIN INT32/BYTE_ARRAY leaves with uncompressed or raw Snappy chunks. -/
def valid : FormatRelation (Scan.Observation String Value) :=
  fun bytes table => ∃ limits, Nonempty (Derivation limits bytes table)

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec
