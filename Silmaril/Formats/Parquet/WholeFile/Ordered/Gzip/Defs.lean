module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Lz4Raw.Defs

/-! The ordered flat PLAIN relation with per-chunk uncompressed, GZIP, raw
Snappy, ZSTD or LZ4_RAW codecs.

This is a new point. `Ordered.Lz4Raw.valid` is unchanged and embeds through
`ChunkCodec.base`. GZIP chunks (codec 2) use the common column walk
(`FlatColumn.CodecProfile.gzip`) and the common PLAIN page callback
`FlatColumn.Plain.decodePage` for both INT32 and BYTE_ARRAY. That callback
applies the footer codec through `ScalarPage` and the existing single-member
GZIP payload path. The GZIP controller-call budget is an explicit resource
limit (`gzipCalls`), not part of the format. Besides its callback evidence,
every GZIP page records `PageBody.Holds` for its exact framed body: the RFC 1952
`ContainerSpec.GzipFile` relation with the V1/V2 level and size handling. It
also records `PageBody.Fits`. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Gzip

open Silmaril.Relational
open Silmaril.Formats.Parquet

inductive ChunkCodec where
  /-- A codec of the uncompressed/Snappy/ZSTD/LZ4_RAW point. -/
  | base (codec : Lz4Raw.ChunkCodec)
  | gzip
  deriving DecidableEq, Repr

def ChunkCodec.profile : ChunkCodec → FlatColumn.CodecProfile
  | .base codec => codec.profile
  | .gzip => .gzip

/-- The supported footer codec ids: 0, 1, 2, 6 and 7. -/
def ChunkCodec.ofId? (id : Int) : Option ChunkCodec :=
  match Lz4Raw.ChunkCodec.ofId? id with
  | some codec => some (.base codec)
  | none => if id = Payload.Codec.gzip.id then some .gzip else none

structure Limits where
  base : Lz4Raw.Limits := {}
  /-- Controller calls for one GZIP member; a resource bound. -/
  gzipCalls : Nat := 1024 * 1024

/-- The page limits of the GZIP PLAIN callback: the shared column caps with the
GZIP call budget. -/
def Limits.scalar (limits : Limits) : ScalarPage.Limits :=
  { Lz4Raw.Limits.scalar limits.base with gzipCalls := limits.gzipCalls }

inductive Int32Error where
  | base (reason : Lz4Raw.Int32Error)
  | gzip (reason : FlatColumn.Plain.PageError)
  deriving DecidableEq, Repr

inductive ByteArrayError where
  | base (reason : Lz4Raw.ByteArrayError)
  | gzip (reason : FlatColumn.Plain.PageError)
  deriving DecidableEq, Repr

def decodeInt32 (limits : Limits) (layout : FlatColumn.Layout) :
    ChunkCodec → FlatColumn.DecodePage Int32 Int32Error
  | .base codec => fun leaf metadata header body =>
    (Lz4Raw.decodeInt32 limits.base layout codec leaf metadata header body).mapError .base
  | .gzip => fun leaf metadata header body =>
    (FlatColumn.Plain.decodePage .int32 limits.scalar layout leaf metadata header body).mapError .gzip

def decodeByteArray (limits : Limits) (layout : FlatColumn.Layout) :
    ChunkCodec → FlatColumn.DecodePage Silmaril.Formats.Bytes ByteArrayError
  | .base codec => fun leaf metadata header body =>
    (Lz4Raw.decodeByteArray limits.base layout codec leaf metadata header body).mapError .base
  | .gzip => fun leaf metadata header body =>
    (FlatColumn.Plain.decodePage (.byteArray limits.base.values) limits.scalar layout
      leaf metadata header body).mapError .gzip

/-- Page evidence. Every page keeps its checksum status and callback result.
GZIP pages also keep the specified page-body relation and the page limits. -/
def PageWire {α ε : Type} (codec : ChunkCodec) (limits : Limits) (layout : FlatColumn.Layout)
    (decode : FlatColumn.DecodePage α ε) (leaf : Footer.SchemaElement)
    (metadata : Footer.ColumnMetadata) (source : Silmaril.Formats.Bytes) (frame : Page.Frame)
    (slots : List (Option α)) : Prop :=
  FlatColumn.CheckedCallbackWire codec.profile limits.base.base.column decode leaf metadata source frame
      slots ∧
    match codec with
    | .base _ => True
    | .gzip => ∃ params expanded,
        FlatColumn.pageParameters layout metadata.codec frame.value = some params ∧
        PageBody.Holds metadata.codec params.sizes params.version
          (FlatColumn.frameBody source frame).toList expanded ∧
        PageBody.Fits limits.scalar params.sizes

def CodecWire {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection} {α ε : Type}
    (codec : ChunkCodec) (binding : FlatColumn.Binding snapshot selection) (limits : Limits)
    (decode : FlatColumn.DecodePage α ε) (index : Nat) (group : Footer.RowGroup)
    (slots : List (Option α)) : Prop :=
  FlatColumn.ColumnWireWith codec.profile binding limits.base.base.column
    (PageWire codec limits selection.layout decode binding.leaf) index group slots

def ColumnWire {snapshot : Snapshot.Checked} (limits : Limits) (index : Nat)
    (group : Footer.RowGroup) :
    (column : String × Kind) → FlatColumn.Binding snapshot (Ordered.selection column) →
      List (Option (Value column.2)) → Prop
  | (_, .int32 layout), binding, slots =>
    ∃ codec, CodecWire codec binding limits (decodeInt32 limits layout codec) index group slots
  | (_, .byteArray layout), binding, slots =>
    ∃ codec, CodecWire codec binding limits (decodeByteArray limits layout codec) index group slots

/-- As `Ordered.Lz4Raw.Derivation`, with codecs 0, 1, 2, 6 or 7 per chunk. -/
structure Derivation (limits : Limits) (bytes : Silmaril.Formats.Bytes)
    (table : Scan.Observation String Value) where
  snapshot : Snapshot.Checked
  checked : Snapshot.check (Failure := Unit) limits.base.base.snapshot bytes = .ok snapshot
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

end Silmaril.Formats.Parquet.WholeFile.Ordered.Gzip
