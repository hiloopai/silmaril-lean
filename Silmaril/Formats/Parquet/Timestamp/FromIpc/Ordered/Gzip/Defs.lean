module

public import Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Defs

/-! Ordered modern INT64 TIMESTAMP with one GZIP PLAIN V1 page per column and group. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip

open FlatInt32Writer
open Arrow.TimestampStream.Ordered (Stream)

structure Limits where
  ordered : Ordered.Limits := {}
  maxPages : Nat := 4096
  maxExpandedBytes : Nat := 16 * 1024 * 1024

inductive Error where
  | ordered (cause : Ordered.Error)
  | pageCount (maximum actual : Nat)
  | expandedBytes (maximum actual : Nat)
  | storedPageBytes (group position maximum actual : Nat)
  deriving DecidableEq, Repr

namespace Internal

structure BodyPlan where
  slots : List (Option Int64)
  bytes : Nat

abbrev ColumnPlan := Compact.ColumnIndex × BodyPlan

structure GroupPlan where
  rows : Nat
  columns : List ColumnPlan

def planColumn (limits : Leaf.Limits) (group rows : Nat) (leaf : Ordered.LeafPlan)
    (column : Arrow.TimestampStream.Ordered.Column) (position : Nat) : Except Ordered.Error ColumnPlan :=
  Ordered.planColumnWith (fun field slots => do
    let size ← FromIpc.Internal.measureBody limits field slots group
    return ⟨← FromIpc.Internal.encodeSlots field slots group, size⟩) group rows leaf column position

/-- Charge every page and its complete expanded PLAIN body before invoking
the compressor. Empty pages also consume a page allowance. -/
def plan (limits : Limits) (source : Stream) : Except Error (List Ordered.LeafPlan × List GroupPlan) := do
  (Ordered.checkBudget limits.ordered source).mapError .ordered
  let count := source.fields.length * source.batches.length
  if count > limits.maxPages then throw (.pageCount limits.maxPages count)
  let leafLimits := limits.ordered.writer.leaf
  let leaves ← (Ordered.bindFields limits.ordered.writer.snapshot.footer.compact.maxBinaryBytes
    source.fields.zipIdx []).mapError .ordered
  let groups ← source.batches.zipIdx.mapM fun (batch, group) => do
    let columns ← (Ordered.planGroupWith (planColumn leafLimits) leaves batch group).mapError .ordered
    return ({ rows := batch.rowCount, columns } : GroupPlan)
  let expanded := (groups.flatMap fun group => group.columns.map (·.2.bytes)).sum
  if expanded > limits.maxExpandedBytes then throw (.expandedBytes limits.maxExpandedBytes expanded)
  return (leaves, groups)

structure Chunk where
  index : Compact.ColumnIndex
  expanded : Nat
  wire : Bytes

/-- One fixed-Huffman GZIP member compresses the whole V1 PLAIN body,
including the definition section for optional leaves. The header is outside it. -/
def writeColumn (limits : Limits) (group position rows start : Nat) (column : ColumnPlan) :
    Except Error (Nat × Chunk) := do
  let (index, plan) := column
  let leaf := limits.ordered.writer.leaf
  let raw := FromIpc.Internal.plainBody index.optional plan.slots
  if raw.length ≠ plan.bytes then throw (.ordered .extent)
  let stored := Bytes.ofList (Compression.Gzip.encoderFixed raw.toList)
  if stored.length > leaf.page.compressedBytes then
    throw (.storedPageBytes group position leaf.page.compressedBytes stored.length)
  let pageLimit := Error.ordered (.page group position (.pageLimit group))
  let some header := PlainV1Writer.encodeHeaderSizes rows raw.length stored.length | throw pageLimit
  if header.length > leaf.framing.maxHeaderBytes then throw pageLimit
  let stop := start + header.length + stored.length
  if stop + 8 > Ordered.fileLimit limits.ordered then throw (.ordered .fileLimit)
  return (stop, ⟨{ index with span := ⟨start, stop⟩ }, header.length + raw.length, header.append stored⟩)

def writeGroup (limits : Limits) (start ordinal : Nat) (group : GroupPlan) :
    Except Error (Nat × List Chunk) := do
  let (stop, reversed) ← group.columns.zipIdx.foldlM (fun (cursor, previous) (column, position) => do
    let (next, chunk) ← writeColumn limits ordinal position group.rows cursor column
    return (next, chunk :: previous)) (start, [])
  return (stop, reversed.reverse)

def writeGroups (limits : Limits) (groups : List GroupPlan) :
    Except Error (Nat × List (Nat × List Chunk)) := do
  let (stop, reversed) ← groups.zipIdx.foldlM (fun (cursor, previous) (group, ordinal) => do
    let (next, chunks) ← writeGroup limits cursor ordinal group
    return (next, (group.rows, chunks) :: previous)) (4, [])
  return (stop, reversed.reverse)

def footerGroup : Nat → List Chunk → Compact.Write Unit :=
  Compact.groupWith (fun rows chunk => Compact.chunkWith 2 Payload.Codec.gzip.id rows chunk.index chunk.expanded)
    (·.expanded)

def serialize (limits : Limits) (source : Stream) : Except Error Bytes := do
  let (leaves, plans) ← plan limits source
  if Ordered.fileLimit limits.ordered < 12 then throw (.ordered .fileLimit)
  let (stop, groups) ← writeGroups limits plans
  let cap := Ordered.footerLimit limits.ordered stop
  let footer ← (Compact.encodeGroupsWith cap
    (leaves.map fun leaf => FromIpc.Internal.leaf leaf.descriptor leaf.index) footerGroup groups).mapError
    (.ordered ∘ .footer)
  let wire := Ordered.assembleWithFooter footer (groups.map fun (_, chunks) => chunks.map (·.wire))
  if wire.length ≠ stop + footer.length + 8 || wire.length > Ordered.fileLimit limits.ordered then
    throw (.ordered .extent)
  return wire

end Internal

/-- Release the file only after the public ordered Parquet reader recovers
the complete source observation, including schema-only and empty groups. -/
def emit (limits : Limits) (source : Stream) : Except Error Bytes := do
  let wire ← Internal.serialize limits source
  (Ordered.certify limits.ordered source wire).mapError .ordered
  return wire

def convert (ipc : Arrow.Limits) (limits : Limits) (input : KBytes) : Except Error Bytes :=
  (Ordered.readSource ipc limits.ordered input).mapError .ordered >>= emit limits

end Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip
