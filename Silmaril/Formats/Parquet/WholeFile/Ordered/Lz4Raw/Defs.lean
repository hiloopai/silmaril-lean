module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Plain.Defs
public import Silmaril.Formats.Parquet.PageBody.Defs

/-! The ordered flat PLAIN relation with per-chunk uncompressed, raw Snappy,
ZSTD or LZ4_RAW codecs.

This is a new point. `Ordered.Zstd.valid` is unchanged and embeds through
`ChunkCodec.base`. LZ4_RAW chunks (codec 7) use the common column walk
(`FlatColumn.CodecProfile.lz4Raw`) and the common PLAIN page callback
`FlatColumn.Plain.decodePage` for both INT32 and BYTE_ARRAY. That callback
applies the footer codec through `ScalarPage` and the existing LZ4_RAW decoder.
Besides the CRC-checked callback evidence, every LZ4_RAW page records
`PageBody.Holds`: the independently specified stored-to-expanded relation for
the exact framed body. It also records `PageBody.Fits` for the page limits. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Lz4Raw

open Silmaril.Relational
open Silmaril.Formats.Parquet

inductive ChunkCodec where
  /-- A codec of the uncompressed/Snappy/ZSTD point. -/
  | base (codec : Zstd.ChunkCodec)
  | lz4Raw
  deriving DecidableEq, Repr

def ChunkCodec.profile : ChunkCodec → FlatColumn.CodecProfile
  | .base codec => codec.profile
  | .lz4Raw => .lz4Raw

/-- The supported footer codec ids: 0, 1, 6 and 7. -/
def ChunkCodec.ofId? (id : Int) : Option ChunkCodec :=
  match Zstd.ChunkCodec.ofId? id with
  | some codec => some (.base codec)
  | none => if id = Payload.Codec.lz4Raw.id then some .lz4Raw else none

abbrev Limits := Zstd.Limits

/-- The page limits of the common PLAIN callback, from the same column caps. -/
def Limits.scalar (limits : Limits) : ScalarPage.Limits := limits.zstd.scalar

inductive Int32Error where
  | base (reason : Zstd.Int32Error)
  | lz4Raw (reason : FlatColumn.Plain.PageError)
  deriving DecidableEq, Repr

inductive ByteArrayError where
  | base (reason : Zstd.ByteArrayError)
  | lz4Raw (reason : FlatColumn.Plain.PageError)
  deriving DecidableEq, Repr

def decodeInt32 (limits : Limits) (layout : FlatColumn.Layout) :
    ChunkCodec → FlatColumn.DecodePage Int32 Int32Error
  | .base codec => fun leaf metadata header body =>
    (Zstd.decodeInt32 limits layout codec leaf metadata header body).mapError .base
  | .lz4Raw => fun leaf metadata header body =>
    (FlatColumn.Plain.decodePage .int32 (Limits.scalar limits) layout leaf metadata header body).mapError .lz4Raw

def decodeByteArray (limits : Limits) (layout : FlatColumn.Layout) :
    ChunkCodec → FlatColumn.DecodePage Silmaril.Formats.Bytes ByteArrayError
  | .base codec => fun leaf metadata header body =>
    (Zstd.decodeByteArray limits layout codec leaf metadata header body).mapError .base
  | .lz4Raw => fun leaf metadata header body =>
    (FlatColumn.Plain.decodePage (.byteArray limits.values) (Limits.scalar limits) layout
      leaf metadata header body).mapError .lz4Raw

/-- Page evidence. Every page keeps its checksum status and callback result.
LZ4_RAW pages also keep the specified page-body relation and the page limits. -/
def PageWire {α ε : Type} (codec : ChunkCodec) (limits : Limits) (layout : FlatColumn.Layout)
    (decode : FlatColumn.DecodePage α ε) (leaf : Footer.SchemaElement)
    (metadata : Footer.ColumnMetadata) (source : Silmaril.Formats.Bytes) (frame : Page.Frame)
    (slots : List (Option α)) : Prop :=
  FlatColumn.CheckedCallbackWire codec.profile limits.base.column decode leaf metadata source frame slots ∧
    match codec with
    | .base _ => True
    | .lz4Raw => ∃ params expanded,
        FlatColumn.pageParameters layout metadata.codec frame.value = some params ∧
        PageBody.Holds metadata.codec params.sizes params.version
          (FlatColumn.frameBody source frame).toList expanded ∧
        PageBody.Fits (Limits.scalar limits) params.sizes

def CodecWire {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection} {α ε : Type}
    (codec : ChunkCodec) (binding : FlatColumn.Binding snapshot selection) (limits : Limits)
    (decode : FlatColumn.DecodePage α ε) (index : Nat) (group : Footer.RowGroup)
    (slots : List (Option α)) : Prop :=
  FlatColumn.ColumnWireWith codec.profile binding limits.base.column
    (PageWire codec limits selection.layout decode binding.leaf) index group slots

def ColumnWire {snapshot : Snapshot.Checked} (limits : Limits) (index : Nat)
    (group : Footer.RowGroup) :
    (column : String × Kind) → FlatColumn.Binding snapshot (Ordered.selection column) →
      List (Option (Value column.2)) → Prop
  | (_, .int32 layout), binding, slots =>
    ∃ codec, CodecWire codec binding limits (decodeInt32 limits layout codec) index group slots
  | (_, .byteArray layout), binding, slots =>
    ∃ codec, CodecWire codec binding limits (decodeByteArray limits layout codec) index group slots

/-- As `Ordered.Zstd.Derivation`, with codecs 0, 1, 6 or 7 per chunk. -/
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

def valid : FormatRelation (Scan.Observation String Value) :=
  fun bytes table => ∃ limits, Nonempty (Derivation limits bytes table)

end Silmaril.Formats.Parquet.WholeFile.Ordered.Lz4Raw
