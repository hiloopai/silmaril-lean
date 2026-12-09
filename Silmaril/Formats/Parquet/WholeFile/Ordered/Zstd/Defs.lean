module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Zstd.Defs

/-! The ordered flat PLAIN relation with per-chunk uncompressed, raw Snappy or
ZSTD codecs.

This is a new point. It leaves `Ordered.Codec.valid`, the 0/1-only policy,
unchanged. `ChunkCodec.base` embeds that policy's codecs, and `Codec.valid`
is proved to be included here. Each chunk, for every footer row group and every
leaf, is read under the codec its own footer metadata declares: 0, 1 or 6.

ZSTD pages reuse the existing proved codec-6 page support:

- INT32 pages use `FlatColumn.Zstd.decodePage`.
- BYTE_ARRAY pages compose `FlatColumn.pageParameters`,
  `FlatColumn.Zstd.prepareFor 0`, `Plain.ByteArray.decode` and
  `FlatPage.reconstruct`, as the existing ZSTD BYTE_ARRAY PLAIN page path does.

Chunk evidence is `FlatColumn.ColumnWireWith` for the chunk's codec, with each
page's checksum status and callback result. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd

open Silmaril.Relational
open Silmaril.Formats.Parquet

inductive ChunkCodec where
  /-- A codec of the 0/1-only policy. -/
  | base (codec : Codec.ChunkCodec)
  | zstd
  deriving DecidableEq, Repr

def ChunkCodec.profile : ChunkCodec → FlatColumn.CodecProfile
  | .base codec => codec.profile
  | .zstd => .zstd

/-- The supported footer codec ids: 0, 1 and 6. -/
def ChunkCodec.ofId? (id : Int) : Option ChunkCodec :=
  match Codec.ChunkCodec.ofId? id with
  | some codec => some (.base codec)
  | none => if id = Payload.Codec.zstd.id then some .zstd else none

structure Limits where
  base : Int32ByteArrayGroup.Limits := {}
  compression : FlatColumn.Zstd.CompressionLimits := ⟨8 * 1024 * 1024, 128 * 1024⟩

/-- The codec-6 page limits, from the same column caps as the other callbacks. -/
def Limits.zstd (limits : Limits) : FlatColumn.Zstd.Limits :=
  let file : Plain.ByteArray.File.Limits :=
    { column := limits.base.column, maxValueBytes := limits.base.maxValueBytes }
  ⟨limits.base.column, file.scalar, limits.compression⟩

def Limits.values (limits : Limits) : Plain.ByteArray.Limits :=
  ({ column := limits.base.column, maxValueBytes := limits.base.maxValueBytes } :
    Plain.ByteArray.File.Limits).values

inductive Int32Error where
  | base (reason : FlatScan.AdapterError)
  | zstd (reason : FlatColumn.Zstd.Error)
  deriving DecidableEq, Repr

inductive ByteArrayError where
  | base (reason : Plain.ByteArray.File.PageError)
  | zstd (reason : FlatColumn.Zstd.Error)
  deriving DecidableEq, Repr

/-- A codec-6 PLAIN BYTE_ARRAY page: the checked ZSTD preparation for
encoding 0, then the PLAIN byte-array values and the level mask. -/
def decodeByteArrayZstd (limits : Limits) (layout : FlatColumn.Layout) :
    FlatColumn.DecodePage Silmaril.Formats.Bytes FlatColumn.Zstd.Error :=
  fun _ metadata header body => do
    let some params := FlatColumn.pageParameters layout metadata.codec header | throw .unsupportedKind
    let page ← FlatColumn.Zstd.prepareFor 0 limits.zstd params body
    let values ← (Plain.ByteArray.decode limits.values (page.mask.count true) page.scalars).mapError
      (.scalar ∘ .plain)
    (FlatPage.reconstruct page.mask values).mapError (.scalar ∘ .levels)

def decodeInt32 (limits : Limits) (layout : FlatColumn.Layout) :
    ChunkCodec → FlatColumn.DecodePage Int32 Int32Error
  | .base codec => fun leaf metadata header body =>
    (Codec.decodeInt32 limits.base layout codec leaf metadata header body).mapError .base
  | .zstd => fun leaf metadata header body =>
    (FlatColumn.Zstd.decodePage limits.zstd layout leaf metadata header body).mapError .zstd

def decodeByteArray (limits : Limits) (layout : FlatColumn.Layout) :
    ChunkCodec → FlatColumn.DecodePage Silmaril.Formats.Bytes ByteArrayError
  | .base _ => fun leaf metadata header body =>
    (Int32ByteArrayGroup.decodeByteArray limits.base layout leaf metadata header body).mapError .base
  | .zstd => fun leaf metadata header body =>
    (decodeByteArrayZstd limits layout leaf metadata header body).mapError .zstd

/-- Chunk evidence under one codec, including each page's checksum status. -/
def CodecWire {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection} {α ε : Type}
    (codec : ChunkCodec) (binding : FlatColumn.Binding snapshot selection) (limits : Limits)
    (decode : FlatColumn.DecodePage α ε) (index : Nat) (group : Footer.RowGroup)
    (slots : List (Option α)) : Prop :=
  FlatColumn.ColumnWireWith codec.profile binding limits.base.column
    (FlatColumn.CheckedCallbackWire codec.profile limits.base.column decode binding.leaf) index group slots

def ColumnWire {snapshot : Snapshot.Checked} (limits : Limits) (index : Nat)
    (group : Footer.RowGroup) :
    (column : String × Kind) → FlatColumn.Binding snapshot (Ordered.selection column) →
      List (Option (Value column.2)) → Prop
  | (_, .int32 layout), binding, slots =>
    ∃ codec, CodecWire codec binding limits (decodeInt32 limits layout codec) index group slots
  | (_, .byteArray layout), binding, slots =>
    ∃ codec, CodecWire codec binding limits (decodeByteArray limits layout codec) index group slots

/-- As `Ordered.Codec.Derivation`, with codecs 0, 1 or 6 per chunk. -/
structure Derivation (limits : Limits) (bytes : Silmaril.Formats.Bytes)
    (table : Scan.Observation String Value) where
  snapshot : Snapshot.Checked
  checked : Snapshot.check (Failure := Unit) limits.base.snapshot bytes = .ok snapshot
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

/-- Ordered flat PLAIN INT32/BYTE_ARRAY leaves with uncompressed, raw Snappy or
ZSTD chunks. -/
def valid : FormatRelation (Scan.Observation String Value) :=
  fun bytes table => ∃ limits, Nonempty (Derivation limits bytes table)

end Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd
