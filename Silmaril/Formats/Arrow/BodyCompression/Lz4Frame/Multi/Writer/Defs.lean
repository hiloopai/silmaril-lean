module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Defs
public import Silmaril.Formats.Arrow.MetadataWriter.Defs
public import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Defs

/-! Measured independent BUFFER/LZ4_FRAME bodies and flat Int32/Utf8 records. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer

open Arrow.Writer (padding BatchInput NamedColumn)
open Compression.Lz4Frame.Multi.Writer (blockCount)

abbrev FramePlan := Compression.Lz4Frame.Multi.Writer.Compress.Prepared
abbrev FrameError := Compression.Lz4Frame.Multi.Writer.Error

inductive Resource where
  | descriptors | physical | expanded | compressed | buffer | blocks | work | signedWidth
  deriving DecidableEq, Repr

inductive Error where
  | limit (resource : Resource) (charged available : Nat)
  | frame (ordinal : Nat) (cause : FrameError)
  | metadata (cause : BodyCompression.MetadataError)
  | input (cause : Arrow.Error)
  | readback (cause : Multi.Error)
  | column (cause : BodyCompression.Error)
  | mismatch
  deriving DecidableEq, Repr

structure Charge where
  physical : Nat
  expanded : Nat
  compressed : Nat
  blocks : Nat
  work : Nat
  deriving DecidableEq, Repr

structure EncodedBody where
  descriptors : List Buffer
  bytes : KBytes
  charge : Charge

namespace Internal

open Compression.Lz4Frame.Multi.Writer.Compress (planningWork prepare emitPrepared)

def check (kind : Resource) (charged available : Nat) : Except Error Unit :=
  if charged ≤ available then .ok () else .error (.limit kind charged available)

def padded (size : Nat) : Nat := size + padding size

def tryFrame (size : Nat) : Bool := 23 + 8 * blockCount size < size

def sourceWork (sizes : List Nat) : Nat :=
  (sizes.map fun size => 4 * (size + 1) + if tryFrame size then planningWork size else 0).sum

/-- Charge all source sizes and the scan allowance before any frame plan. -/
def checkSources (limits : Multi.Limits) (reserved : Nat) (sizes : List Nat) : Except Error Unit := do
  check .descriptors sizes.length limits.body.buffers
  check .expanded sizes.sum limits.body.expandedBytes
  check .buffer (sizes.foldl max 0) limits.body.bufferBytes
  check .signedWidth (sizes.foldl max 0) (2^63 - 1)
  check .work (reserved + sourceWork sizes) limits.quota.work

inductive Piece where
  | empty
  | literal (source : ByteArray)
  | compressed (source : ByteArray) (frame : FramePlan source)

def select (source : ByteArray) : Piece :=
  if source.size = 0 then .empty
  else if tryFrame source.size then
    let frame := prepare source
    if padded (8 + frame.encodedSize) < padded (8 + source.size) then .compressed source frame
    else .literal source
  else .literal source

def Piece.prefix : Piece → LengthPrefix
  | .empty => .empty
  | .literal _ => .literal
  | .compressed source _ => .compressed source.size

def Piece.expanded : Piece → Nat
  | .empty => 0
  | .literal source | .compressed source _ => source.size

def Piece.compressedSize : Piece → Nat
  | .compressed _ frame => frame.encodedSize
  | _ => 0

def Piece.physical : Piece → Nat
  | .empty => 0
  | .literal source => padded (8 + source.size)
  | .compressed _ frame => padded (8 + frame.encodedSize)

def Piece.blocks : Piece → Nat
  | .compressed source _ => blockCount source.size
  | _ => 0

def Piece.assemblyWork : Piece → Nat
  | .compressed source frame => 32 * (frame.encodedSize + source.size + blockCount source.size)
  | _ => 0

def measure (reserved : Nat) (pieces : List Piece) (sizes : List Nat) : Charge :=
  let physical := (pieces.map Piece.physical).sum
  let expanded := sizes.sum
  let compressed := (pieces.map Piece.compressedSize).sum
  let blocks := (pieces.map Piece.blocks).sum
  let work := reserved + sourceWork sizes + (pieces.map Piece.assemblyWork).sum +
    64 * (physical + expanded + pieces.length + blocks)
  ⟨physical, expanded, compressed, blocks, work⟩

def checkCarrier (limits : Multi.Limits) (pieces : List Piece) (charge : Charge) : Except Error Unit := do
  check .signedWidth charge.physical (2^63 - 1)
  check .physical charge.physical limits.body.bodyBytes
  check .compressed charge.compressed limits.body.compressedBytes
  check .blocks charge.blocks limits.quota.blocks
  check .buffer ((pieces.map fun piece => piece.compressedSize + piece.expanded).foldl max 0)
    limits.body.bufferBytes

def encodePiece (limits : Multi.Limits) (ordinal : Nat) : Piece → Except Error (List UInt8)
  | .empty => .ok []
  | .literal source => .ok (KBytes.unpack 8 (2^64 - 1) ++ source.data.toList)
  | .compressed source frame => do
    let bounds : Compression.Lz4Frame.Multi.Writer.Limits :=
      ⟨frame.encodedSize, source.size, blockCount source.size, limits.quota.work⟩
    let wire ← (emitPrepared bounds frame).mapError (.frame ordinal)
    return KBytes.unpack 8 source.size ++ wire

def pack (pieces : List (List UInt8)) : List Buffer × KBytes :=
  Arrow.Writer.packBuffers 0 (pieces.map BodyCompression.Internal.pack)

end Internal

structure Readback (limits : Multi.Limits) (reserved : Nat) (sources : List ByteArray)
    (body : EncodedBody) : Prop where
  packed : ∃ pieces, body.descriptors = (Internal.pack pieces).1 ∧
    body.bytes = BodyCompression.Internal.pack (Internal.pack pieces).2.toList
  decoded : ∃ (plans : List Internal.Piece) (buffers : List Expanded),
    plans = sources.map Internal.select ∧
    Multi.readBody limits body.bytes.len body.bytes body.descriptors = .ok buffers ∧
    buffers.map (fun buffer => (buffer.plan.lengthPrefix, buffer.blocks)) =
      plans.map (fun plan => (plan.prefix, plan.blocks)) ∧
    buffers.map (fun buffer => buffer.bytes.toList) = sources.map (fun source => source.data.toList)
  measured : body.bytes.len = body.charge.physical
  charged : body.charge = Internal.measure reserved (sources.map Internal.select) (sources.map ByteArray.size)
  workBound : body.charge.work ≤ limits.quota.work

namespace Internal

structure CheckedBody (limits : Multi.Limits) (reserved : Nat) (sources : List ByteArray) where
  body : EncodedBody
  buffers : List Expanded
  readback : Readback limits reserved sources body
  decoded : Multi.readBody limits body.bytes.len body.bytes body.descriptors = .ok buffers

def emitChecked (limits : Multi.Limits) (reserved : Nat) (sources : List ByteArray) :
    Except Error (CheckedBody limits reserved sources) := do
  let count := (sources.take (min limits.body.buffers (limits.quota.work / 4) + 1)).length
  check .descriptors count limits.body.buffers
  check .work (reserved + 4 * count) limits.quota.work
  let sizes := sources.map ByteArray.size
  checkSources limits reserved sizes
  let plans := sources.map select
  let charge := measure reserved plans sizes
  checkCarrier limits plans charge
  if workBound : charge.work ≤ limits.quota.work then
    let pieces ← plans.zipIdx.mapM fun (plan, index) => encodePiece limits index plan
    let packed := pack pieces
    let descriptors := packed.1
    let body := BodyCompression.Internal.pack packed.2.toList
    if measured : body.len = charge.physical then
      match decoded : Multi.readBody limits body.len body descriptors with
      | .error cause => throw (.readback cause)
      | .ok buffers =>
        if exact : buffers.map (fun buffer => (buffer.plan.lengthPrefix, buffer.blocks)) =
            plans.map (fun plan => (plan.prefix, plan.blocks)) ∧
            buffers.map (fun buffer => buffer.bytes.toList) =
              sources.map (fun source => source.data.toList) then
          return ⟨⟨descriptors, body, charge⟩, buffers,
            ⟨⟨pieces, rfl, rfl⟩, ⟨plans, buffers, rfl, decoded, exact⟩, measured, rfl, workBound⟩,
            decoded⟩
        else throw .mismatch
    else throw .mismatch
  else throw (.limit .work charge.work limits.quota.work)

end Internal

/-- Emit an aligned record body from already materialized logical buffers. -/
def emitBody (limits : Multi.Limits) (sources : List ByteArray) : Except Error EncodedBody :=
  (Internal.emitChecked limits 0 sources).map Internal.CheckedBody.body

/-- One record's standalone metadata and body, ready for Arrow continuation framing. -/
structure Record where
  metadata : KBytes
  body : EncodedBody

def recordBodyLimits (limits : Multi.Limits) (observation : ObservationLimits) : Multi.Limits :=
  { limits with body.bodyBytes := min limits.body.bodyBytes observation.ipc.bodyBytes }

def logicalBuffers (input : BatchInput) : List ByteArray :=
  input.columns.flatMap fun column => column.values.emit.map KBytes.toByteArray

def logicalSizes (input : BatchInput) : List Nat :=
  input.columns.flatMap fun column => column.values.bufferSizes

def metadataSize (input : BatchInput) : Nat :=
  MetadataWriter.Wire.lz4BatchSize input.columns.length (logicalSizes input).length

def recordWork (input : BatchInput) : Nat :=
  32 * ((logicalSizes input).sum + input.columns.length * input.rowCount + metadataSize input)

structure RecordReadback (limits : Multi.Limits) (observation : ObservationLimits)
    (input : BatchInput) (record : Record) : Prop where
  body : Readback (recordBodyLimits limits observation) (recordWork input) (logicalBuffers input)
    record.body
  metadataExtent : record.metadata.len = metadataSize input
  decoded : ∃ metadata buffers,
    BodyCompression.readLz4Metadata observation.ipc input.fields record.metadata = .ok metadata ∧
    metadata = ⟨⟨input.rowCount, input.columns.map NamedColumn.node, record.body.descriptors⟩,
      record.body.bytes.len⟩ ∧
    metadata.batch.Fits input.fields record.body.bytes.len ∧
    Multi.readBody (recordBodyLimits limits observation) record.body.bytes.len
      record.body.bytes record.body.descriptors = .ok buffers ∧
    BodyCompression.Internal.readColumnsUsing Expanded.bytes 0 input.fields metadata.batch.nodes buffers =
      .ok (input.columns.map fun column => column.values.observe)

namespace Internal

open MetadataWriter.Wire (lz4BatchBytes)

def boundedRows (rows : Nat) : Arrow.Writer.ColumnValues → Bool
  | .int32 slots => (slots.take (rows + 1)).length == rows
  | .utf8 slots => (slots.take (rows + 1)).length == rows

def emitRecordChecked (limits : Multi.Limits) (observation : ObservationLimits) (input : BatchInput) :
    Except Error {record : Record // RecordReadback limits observation input record} := do
  let ipc := observation.ipc
  let bodyLimits := recordBodyLimits limits observation
  let fieldCap := min ipc.fields (min (bodyLimits.body.buffers / 2) (limits.quota.work / 32))
  let fields := (input.columns.take (fieldCap + 1)).length
  if fields > ipc.fields then throw (.input (.limit .fields))
  if input.rowCount > ipc.rows then throw (.input (.limit .rows))
  check .descriptors (2 * fields) bodyLimits.body.buffers
  check .work (32 * (fields * input.rowCount + fields)) limits.quota.work
  (Body.checkBudget observation fields input.rowCount).mapError .input
  if !input.columns.all (fun column => boundedRows input.rowCount column.values) then
    throw (.input (.malformed .batchLayout))
  (Arrow.Writer.checkInput observation input).mapError .input
  let sizes := logicalSizes input
  let size := metadataSize input
  if size ≥ 2^31 then throw (.input (.malformed .metadataLength))
  if size > ipc.metadataBytes then throw (.input (.limit .metadataBytes))
  let reserved := recordWork input
  checkSources bodyLimits reserved sizes
  let sources := logicalBuffers input
  if sources.map ByteArray.size ≠ sizes then throw .mismatch
  let checked ← emitChecked bodyLimits reserved sources
  let body := checked.body
  let batch : RecordBatch := ⟨input.rowCount, input.columns.map NamedColumn.node, body.descriptors⟩
  let metadata := lz4BatchBytes batch body.bytes.len
  if measured : metadata.len = size then
    match decoded : BodyCompression.readLz4Metadata ipc input.fields metadata with
    | .error cause => throw (.metadata cause)
    | .ok actual =>
      if exact : actual = ⟨batch, body.bytes.len⟩ then
        if fits : actual.batch.Fits input.fields body.bytes.len then
          match observed : BodyCompression.Internal.readColumnsUsing Expanded.bytes 0
              input.fields actual.batch.nodes checked.buffers with
          | .error cause => throw (.column cause)
          | .ok columns =>
            if same : columns = input.columns.map (fun column => column.values.observe) then
              return ⟨⟨metadata, body⟩, checked.readback, measured, actual, checked.buffers, decoded,
                exact, fits, checked.decoded, same ▸ observed⟩
            else throw .mismatch
        else throw .mismatch
      else throw .mismatch
  else throw .mismatch

end Internal

/-- Write one flat signed Int32/Utf8 V5 BUFFER/LZ4_FRAME record. -/
def emitRecord (limits : Multi.Limits) (observation : ObservationLimits) (input : BatchInput) :
    Except Error Record :=
  (Internal.emitRecordChecked limits observation input).map Subtype.val

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer
