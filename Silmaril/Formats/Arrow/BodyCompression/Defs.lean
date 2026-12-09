module

public import Silmaril.Formats.Arrow.Body.Defs
public import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Defs

/-! A standalone little-endian Arrow V5 BUFFER/ZSTD RecordBatch reader for
flat signed Int32 and Utf8. The caller pairs the two metadata slices and the
exact RecordBatch body. Descriptor offsets are relative to that original body. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.BodyCompression

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.CheckedFrame

structure Limits where
  observation : ObservationLimits := { totalCells := 1024 * 1024 }
  expandedBytes : Nat := 64 * 1024 * 1024
  zstdWindow : Nat := 8 * 1024 * 1024
  commandsPerBlock : Nat := 131072 / 3
  /-- Maximum charged visits to retained Zstd history bytes across one batch. -/
  historyWork : Nat := 512 * 1024 * 1024
  /-- Aggregate physical block headers, including empty and terminal blocks. -/
  blocks : Nat := 4096
  /-- Aggregate compressed block charge for table construction, literals and commands. -/
  entropyWork : Nat := 2 * 1024 * 1024
  /-- Maximum per-buffer materialization. For Zstd this counts wire payload plus declared output. -/
  bufferBytes : Nat := 2 * 1024 * 1024
  /-- Aggregate Zstd wire payload bytes converted to lists, including any suffix. -/
  compressedBytes : Nat := 8 * 1024 * 1024
  /-- Aggregate field-name bytes materialized from the Schema. -/
  schemaNameBytes : Nat := 8 * 1024 * 1024
  deriving Repr

inductive Source where
  | schema | record | body
  deriving DecidableEq, Repr

inductive BufferError where
  | truncatedPrefix (wireLength : Nat)
  | invalidLengthWord (encoded : Nat)
  | expandedLength (declared actual : Nat)
  | zstd (cause : Huffman.Error)
  deriving DecidableEq, Repr

inductive Error where
  | schema (cause : Arrow.Error)
  | metadata (cause : MetadataError)
  | body (cause : Arrow.Error)
  | sourceRepresentation (source : Source)
  | schemaNameBytesLimit (charged limit : Nat)
  | buffer (index : Nat) (cause : BufferError)
  | expansionLimit (declared limit : Nat)
  | historyWorkLimit (charged limit : Nat)
  | blockLimit (charged limit : Nat)
  | entropyWorkLimit (charged limit : Nat)
  | bufferBytesLimit (index charged limit : Nat)
  | compressedBytesLimit (charged limit : Nat)
  | column (index : Nat) (cause : Arrow.Error)
  deriving DecidableEq, Repr

inductive Encoding where
  | empty
  | literal
  | zstd (declared : Nat)
  deriving DecidableEq, Repr

/-- The range always includes the original length prefix, when present.
Padding between descriptors stays in the original body. -/
structure BufferPlan where
  wire : Buffer
  encoding : Encoding
  deriving DecidableEq, Repr

def BufferPlan.expandedLength (plan : BufferPlan) : Nat :=
  match plan.encoding with
  | .empty => 0
  | .literal => plan.wire.length - 8
  | .zstd declared => declared

structure ExpandedBuffer where
  plan : BufferPlan
  bytes : KBytes

structure Observed where
  fields : List Field
  metadata : Metadata
  buffers : List ExpandedBuffer
  columns : List Column

def zstdLimits (limits : Limits) (payloadLength declared : Nat) : Huffman.Limits :=
  ⟨⟨payloadLength, declared, limits.zstdWindow⟩, limits.commandsPerBlock, ⟨128, ⟨256, 11⟩⟩⟩

/-- The span after the eight-byte length word. Both the scanner and decoder
use this extent, excluding any inter-buffer padding. -/
def payloadSpan (wire : Buffer) : Buffer := ⟨wire.offset + 8, wire.length - 8⟩

def payload (body : KBytes) (wire : Buffer) : KBytes :=
  let span := payloadSpan wire
  body.slice span.offset span.length

/-- The codec-independent interpretation of the signed Arrow length word. -/
inductive LengthPrefix where
  | empty
  | literal
  | compressed (declared : Nat)
  deriving DecidableEq, Repr

def LengthPrefix.Wire (body : KBytes) (wire : Buffer) : LengthPrefix → Prop
  | .empty => wire.length = 0
  | .literal => 8 ≤ wire.length ∧ body.readLE wire.offset 8 = some (2^64 - 1)
  | .compressed declared => 8 ≤ wire.length ∧ declared < 2^63 ∧
      body.readLE wire.offset 8 = some declared

def LengthPrefix.zstdEncoding : LengthPrefix → Encoding
  | .empty => .empty
  | .literal => .literal
  | .compressed declared => .zstd declared

def EncodingWire (body : KBytes) (wire : Buffer) : Encoding → Prop
  | .empty => LengthPrefix.Wire body wire .empty
  | .literal => LengthPrefix.Wire body wire .literal
  | .zstd declared => LengthPrefix.Wire body wire (.compressed declared)

def BufferWire (limits : Limits) (body : KBytes) (buffer : ExpandedBuffer) : Prop :=
  let plan := buffer.plan
  let wire := plan.wire
  let input := ((body.toList.drop (wire.offset + 8)).take (wire.length - 8))
  EncodingWire body wire plan.encoding ∧ buffer.bytes.wf = true ∧
  buffer.bytes.len = plan.expandedLength ∧
  match plan.encoding with
  | .empty => buffer.bytes.toList = []
  | .literal => buffer.bytes.toList = input
  | .zstd declared => ∃ header,
      Huffman.FrameWire (zstdLimits limits (wire.length - 8) declared) input
        buffer.bytes.toList header ∧ header.windowSize ≤ limits.zstdWindow

/-- The logical buffers retain the physical descriptor order and exact
payload interpretation independently of the typed column layout. -/
structure BuffersWire (limits : Limits) (body : KBytes) (wires : List Buffer)
    (buffers : List ExpandedBuffer) : Prop where
  source : body.wf = true
  layout : BuffersFit body.len 0 wires
  descriptors : buffers.map (·.plan.wire) = wires
  exact : ∀ buffer ∈ buffers, BufferWire limits body buffer
  expandedBound : (buffers.map (·.bytes.len)).sum ≤ limits.expandedBytes

/-- Consume exactly the buffers required by each primitive field. -/
def nextColumnUsing {Buffer : Type} (bytes : Buffer → KBytes) :
    FieldType → List Buffer → Option (Body.ColumnBuffers × List Buffer)
  | .int32, validity :: data :: rest => some (.int32 (bytes validity) (bytes data), rest)
  | .utf8, validity :: offsets :: data :: rest =>
    some (.utf8 (bytes validity) (bytes offsets) (bytes data), rest)
  | _, _ => none

abbrev nextColumn := nextColumnUsing ExpandedBuffer.bytes

/-- The reused typed column relation over the expanded descriptor view. -/
def ColumnsWireUsing {Buffer : Type} (bytes : Buffer → KBytes) :
    List Field → List FieldNode → List Buffer → List Column → Prop
  | [], [], [], [] => True
  | field :: fields, node :: nodes, buffers, column :: columns =>
    ∃ physical rest, nextColumnUsing bytes field.type buffers = some (physical, rest) ∧
      Body.ColumnWire node physical column ∧ ColumnsWireUsing bytes fields nodes rest columns
  | _, _, _, _ => False

abbrev ColumnsWire := ColumnsWireUsing ExpandedBuffer.bytes

structure BatchWire (limits : Limits) (schema record body : KBytes) (observed : Observed) : Prop where
  schemaExact : readSchema limits.observation.ipc schema = .ok observed.fields
  metadataExact : readMetadata limits.observation.ipc observed.fields record = .ok observed.metadata
  bodySource : body.wf = true
  bodyExtent : observed.metadata.bodyLength = body.len
  bodyAligned : body.len % 8 = 0
  bodyBound : body.len ≤ limits.observation.ipc.bodyBytes
  layout : observed.metadata.batch.Fits observed.fields body.len
  observationBudget :
    Body.checkBudget limits.observation observed.fields.length observed.metadata.batch.rowCount = .ok ()
  descriptorsExact : observed.buffers.map (·.plan.wire) = observed.metadata.batch.buffers
  exact : ∀ buffer ∈ observed.buffers, BufferWire limits body buffer
  expandedBound : (observed.buffers.map (·.bytes.len)).sum ≤ limits.expandedBytes
  columnsExact : ColumnsWire observed.fields observed.metadata.batch.nodes observed.buffers observed.columns

namespace Internal

/-- Refuse oversized inputs using the cached root lengths before inspecting any tree. -/
def checkInputSizes (limits : Arrow.Limits) (schema record body : KBytes) : Except Error Unit :=
  if schema.len > limits.metadataBytes then .error (.schema (.limit .metadataBytes))
  else if record.len > limits.metadataBytes then .error (.metadata (.metadata (.limit .metadataBytes)))
  else if body.len > limits.bodyBytes then .error (.body (.limit .bodyBytes))
  else .ok ()

/-- Bound work per random byte access even for a caller-constructed byte rope.
Every internal node covers a byte, so at each depth their number is bounded by
the source length. -/
def compactSource : Nat → KBytes → Bool
  | _, .leaf size value => size ≤ 4096 && value < 256 ^ 4096
  | fuel + 1, .node size left right =>
    if size != left.len + right.len then true -- The reader reports a malformed source.
    else size != 0 && compactSource fuel left && compactSource fuel right
  | 0, .node .. => false

def checkSource (source : Source) (bytes : KBytes) : Except Error Unit :=
  if compactSource 32 bytes then .ok () else .error (.sourceRepresentation source)

def checkSchemaNames (limits : Limits) (schema : KBytes) : Except Error Unit := do
  let charged ← (schemaNameBytes limits.observation.ipc schema).mapError .schema
  if limits.schemaNameBytes < charged then throw (.schemaNameBytesLimit charged limits.schemaNameBytes)

/-- Inspect only the descriptor and at most eight original bytes. In
particular an empty descriptor claims no prefix or padding. -/
def readLengthPrefix (body : KBytes) (wire : Buffer) : Except BufferError LengthPrefix :=
  if wire.length = 0 then .ok .empty
  else if wire.length < 8 then .error (.truncatedPrefix wire.length)
  else match body.readLE wire.offset 8 with
    | none => .error (.truncatedPrefix wire.length)
    | some word =>
      if word = 2^64 - 1 then .ok .literal
      else if word ≥ 2^63 then .error (.invalidLengthWord word)
      else .ok (.compressed word)

def planBuffer (body : KBytes) (wire : Buffer) : Except BufferError BufferPlan :=
  (readLengthPrefix body wire).map fun length => ⟨wire, length.zstdEncoding⟩

def planBuffers (body : KBytes) : Nat → List Buffer → Except Error (List BufferPlan)
  | _, [] => .ok []
  | index, wire :: rest => do
    let plan ← (planBuffer body wire).mapError (.buffer index)
    let plans ← planBuffers body (index + 1) rest
    return plan :: plans

/-- Pack bounded leaves so reads of the expanded buffer can descend a tree. -/
def pack (bytes : List UInt8) : KBytes :=
  if bytes.length ≤ 256 then .leaf bytes.length (KBytes.leVal bytes)
  else
    let half := bytes.length / 2
    pack (bytes.take half) ++ pack (bytes.drop half)
termination_by bytes.length
decreasing_by all_goals simp [List.length_take, List.length_drop]; omega

def expandBuffer (limits : Limits) (body : KBytes) (plan : BufferPlan) :
    Except BufferError ExpandedBuffer :=
  match plan.encoding with
  | .empty => .ok ⟨plan, KBytes.empty⟩
  | .literal => .ok ⟨plan, payload body plan.wire⟩
  | .zstd declared => do
    let input := payload body plan.wire
    let bytes ← (Huffman.decode (zstdLimits limits input.len declared) input.toList).mapError .zstd
    if bytes.length = declared then .ok ⟨plan, pack bytes⟩
    else .error (.expandedLength declared bytes.length)

def expandBuffers (limits : Limits) (body : KBytes) :
    Nat → List BufferPlan → Except Error (List ExpandedBuffer)
  | _, [] => .ok []
  | index, plan :: rest => do
    let buffer ← (expandBuffer limits body plan).mapError (.buffer index)
    let buffers ← expandBuffers limits body (index + 1) rest
    return buffer :: buffers

def readColumnsUsing {Buffer : Type} (bytes : Buffer → KBytes) :
    Nat → List Field → List FieldNode → List Buffer → Except Error (List Column)
  | _, [], [], [] => .ok []
  | index, field :: fields, node :: nodes, buffers => do
    let some (physical, rest) := nextColumnUsing bytes field.type buffers | throw (.column index (.malformed .batchLayout))
    let column ← (Body.readColumn node physical).mapError (.column index)
    let columns ← readColumnsUsing bytes (index + 1) fields nodes rest
    return column :: columns
  | index, _, _, _ => .error (.column index (.malformed .batchLayout))

abbrev readColumns := readColumnsUsing ExpandedBuffer.bytes

def checkBodyExtent (declared actual : Nat) : Except Arrow.Error Unit :=
  if declared > actual then .error (.malformed .truncated)
  else if declared ≠ actual ∨ actual % 8 ≠ 0 then .error (.malformed .bodyLength)
  else .ok ()

def checkBodySource (body : KBytes) : Except Arrow.Error Unit :=
  if body.wf then .ok () else .error (.malformed .source)

def checkExpansion (limit : Nat) (plans : List BufferPlan) : Except Error Unit :=
  let total := (plans.map BufferPlan.expandedLength).sum
  if total > limit then .error (.expansionLimit total limit) else .ok ()

structure FrameWork where
  blocks : Nat := 0
  history : Nat := 0
  entropy : Nat := 0

/-- Inspect three bytes per block and advance over its checked wire extent.
The retained bound starts empty in each dictionary-free frame. It charges
append and extract, plus the first history copy, array-to-list conversion and
prefix drop for a compressed block. The entropy charge covers fixed table
work plus the literal and command capacities of a compressed block. -/
def scanFrameWork (limits : Limits) (body : KBytes) (header : Header) (declared : Nat)
    (offset available retained : Nat) (work : FrameWork) : Except Error FrameWork := do
  if available < 3 then return work
  let some first := body.get? offset | return work
  let some second := body.get? (offset + 1) | return work
  let some third := body.get? (offset + 2) | return work
  let block := BlockHeader.ofBytes first second third
  let blocks := work.blocks + 1
  if limits.blocks < blocks then throw (.blockLimit blocks limits.blocks)
  let work := { work with blocks }
  let maximum := blockMaximum header
  if block.size > maximum || block.kind == 3 then return work
  let extent := 3 + (if block.kind == 1 then 1 else block.size)
  if available < extent then return work
  let history := work.history + (if block.kind == 2 then 5 else 2) * retained
  if limits.historyWork < history then throw (.historyWorkLimit history limits.historyWork)
  let entropy := if block.kind == 2 then
    let blockLimits := Sequences.blockLimits header limits.commandsPerBlock declared
    work.entropy + 65536 + blockLimits.execution.capacity + blockLimits.sequences.sequences
  else work.entropy
  if limits.entropyWork < entropy then throw (.entropyWorkLimit entropy limits.entropyWork)
  let work := ⟨blocks, history, entropy⟩
  if block.last then return work
  let outputBound := if block.kind == 2 then maximum else block.size
  scanFrameWork limits body header declared (offset + extent) (available - extent)
    (min (min header.windowSize declared) (retained + outputBound)) work
termination_by available

/-- Width of the magic and frame header, from the original descriptor byte.
The widest header takes 18 bytes including magic. -/
def frameHeaderLength (body : KBytes) (wire : Buffer) : Nat :=
  let span := payloadSpan wire
  if span.length ≤ 4 then 4
  else
    let flags := body.byte (span.offset + 4)
    let single := flags / 32 % 2 = 1
    5 + (if single then 0 else 1) + didFieldSize (flags % 4) + fcsFieldSize (flags / 64) single

def framePrefix (body : KBytes) (wire : Buffer) : List UInt8 :=
  let span := payloadSpan wire
  (body.slice span.offset (min span.length (frameHeaderLength body wire))).toList

/-- Use the same opener as the decoder on the bounded prefix. Its remainder
gives the first block offset. Invalid envelopes and incomplete chains still
go through the exact frame decoder. -/
def measureFrameWork (limits : Limits) (body : KBytes) (plans : List BufferPlan) :
    Except Error FrameWork := do
  let mut work : FrameWork := {}
  for plan in plans do
    if let .zstd declared := plan.encoding then
      let span := payloadSpan plan.wire
      if span.offset + span.length ≤ body.len then
        let headerBytes := framePrefix body plan.wire
        let frameLimits := (zstdLimits limits span.length declared).frame
        if let .ok (_, header, suffix) := CheckedFrame.Internal.openFrame frameLimits headerBytes then
          let consumed := headerBytes.length - suffix.length
          work ← scanFrameWork limits body header declared (span.offset + consumed)
            (span.length - consumed) 0 work
  return work

def checkFrameWork (limits : Limits) (body : KBytes) (plans : List BufferPlan) : Except Error Unit :=
  (measureFrameWork limits body plans).map fun _ => ()

/-- Bound list materialization even for an invalid suffix. Literal buffers
need this cap because the typed Utf8 reader can convert an entire value. -/
def measureBufferBytes (limits : Limits) (plans : List BufferPlan) : Except Error Nat := do
  let mut compressed := 0
  for (plan, index) in plans.zipIdx do
    let wire := match plan.encoding with
      | .zstd _ => (payloadSpan plan.wire).length
      | _ => 0
    let bytes := wire + plan.expandedLength
    if limits.bufferBytes < bytes then throw (.bufferBytesLimit index bytes limits.bufferBytes)
    compressed := compressed + wire
    if limits.compressedBytes < compressed then
      throw (.compressedBytesLimit compressed limits.compressedBytes)

  return compressed

def checkBufferBytes (limits : Limits) (plans : List BufferPlan) : Except Error Unit :=
  (measureBufferBytes limits plans).map fun _ => ()

/-- Checked descriptor plans and the work charged by the existing preflight scanners. -/
structure Prepared where
  plans : List BufferPlan
  work : FrameWork
  compressed : Nat

def openSchema (limits : Limits) (schema : KBytes) : Except Error (List Field) := do
  checkSource .schema schema
  checkSchemaNames limits schema
  (readSchema limits.observation.ipc schema).mapError .schema

def openRecord (ipc : Arrow.Limits) (fields : List Field) (record : KBytes) : Except Error Metadata := do
  checkSource .record record
  (readMetadata ipc fields record).mapError .metadata

/-- Check the aggregate codec charges of already validated descriptors
before materializing any payload. -/
def prepareBuffers (limits : Limits) (body : KBytes) (wires : List Buffer) : Except Error Prepared := do
  let plans ← planBuffers body 0 wires
  checkExpansion limits.expandedBytes plans
  let work ← measureFrameWork limits body plans
  let compressed ← measureBufferBytes limits plans
  return ⟨plans, work, compressed⟩

/-- No expanded payload or typed column is materialized during preflight. -/
def prepare (limits : Limits) (fields : List Field) (metadata : Metadata) (body : KBytes) :
    Except Error Prepared := do
  (checkBodyExtent metadata.bodyLength body.len).mapError .body
  checkSource .body body
  (checkBodySource body).mapError .body
  let _ ← (validateBatch fields metadata.batch body).mapError .body
  (Body.checkBudget limits.observation fields.length metadata.batch.rowCount).mapError .body
  prepareBuffers limits body metadata.batch.buffers

def decodePrepared (limits : Limits) (fields : List Field) (metadata : Metadata)
    (body : KBytes) (prepared : Prepared) : Except Error Observed := do
  let buffers ← expandBuffers limits body 0 prepared.plans
  let columns ← readColumns 0 fields metadata.batch.nodes buffers
  return ⟨fields, metadata, buffers, columns⟩

end Internal

/-- The flat Arrow profile has at most three buffers per schema field. -/
def descriptorCap (limits : Limits) : Nat := 3 * limits.observation.ipc.fields

/-- Expand one exact padded BUFFER/ZSTD body using its physical descriptors.
The typed batch and stream readers use the same preflight and expander. -/
def readBuffers (limits : Limits) (declared : Nat) (body : KBytes) (wires : List Buffer) :
    Except Error (List ExpandedBuffer) :=
  let cap := descriptorCap limits
  if body.len > limits.observation.ipc.bodyBytes then .error (.body (.limit .bodyBytes))
  else if (wires.take (cap + 1)).length > cap then .error (.body (.limit .fields))
  else do
    (Internal.checkBodyExtent declared body.len).mapError .body
    Internal.checkSource .body body
    (Internal.checkBodySource body).mapError .body
    if BuffersFit body.len 0 wires then
      let prepared ← Internal.prepareBuffers limits body wires
      Internal.expandBuffers limits body 0 prepared.plans
    else .error (.body (.malformed .batchLayout))

/-- Check cached input sizes before walking the input trees. Check the original
layout, cell budget, aggregate expansion, frame work and byte budgets before
slicing payloads or decoding frames. -/
def readBatch (limits : Limits) (schema record body : KBytes) : Except Error Observed := do
  let ipc := limits.observation.ipc
  Internal.checkInputSizes ipc schema record body
  let fields ← Internal.openSchema limits schema
  let metadata ← Internal.openRecord ipc fields record
  let prepared ← Internal.prepare limits fields metadata body
  Internal.decodePrepared limits fields metadata body prepared

end Silmaril.Formats.Arrow.BodyCompression
