module

public import Silmaril.Formats.Arrow.Body.Defs
public import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Defs

/-! A standalone little-endian Arrow V5 BUFFER/ZSTD RecordBatch reader for
flat signed Int32 and Utf8. The caller pairs the two metadata slices and the
exact RecordBatch body. Descriptor offsets are relative to that original body. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.BodyCompression

open Silmaril.Formats.Compression.Zstd.CheckedFrame

structure Limits where
  observation : ObservationLimits := {}
  expandedBytes : Nat := 64 * 1024 * 1024
  zstdWindow : Nat := 8 * 1024 * 1024
  commandsPerBlock : Nat := 131072 / 3
  deriving Repr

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
  | buffer (index : Nat) (cause : BufferError)
  | expansionLimit (declared limit : Nat)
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

/-- Exact bytes from the original descriptor after the eight-byte length word. -/
def payload (body : KBytes) (wire : Buffer) : KBytes :=
  body.slice (wire.offset + 8) (wire.length - 8)

def EncodingWire (body : KBytes) (wire : Buffer) : Encoding → Prop
  | .empty => wire.length = 0
  | .literal => 8 ≤ wire.length ∧ body.readLE wire.offset 8 = some (2^64 - 1)
  | .zstd declared => 8 ≤ wire.length ∧ declared < 2^63 ∧
      body.readLE wire.offset 8 = some declared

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

/-- Consume exactly the buffers required by each primitive field. -/
def nextColumn : FieldType → List ExpandedBuffer → Option (Body.ColumnBuffers × List ExpandedBuffer)
  | .int32, validity :: data :: rest => some (.int32 validity.bytes data.bytes, rest)
  | .utf8, validity :: offsets :: data :: rest =>
    some (.utf8 validity.bytes offsets.bytes data.bytes, rest)
  | _, _ => none

/-- The reused typed column relation over the expanded descriptor view. -/
def ColumnsWire : List Field → List FieldNode → List ExpandedBuffer → List Column → Prop
  | [], [], [], [] => True
  | field :: fields, node :: nodes, buffers, column :: columns =>
    ∃ physical rest, nextColumn field.type buffers = some (physical, rest) ∧
      Body.ColumnWire node physical column ∧ ColumnsWire fields nodes rest columns
  | _, _, _, _ => False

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

/-- Inspect only the descriptor and at most eight original bytes. In
particular an empty descriptor claims no prefix or padding. -/
def planBuffer (body : KBytes) (wire : Buffer) : Except BufferError BufferPlan :=
  if wire.length = 0 then .ok ⟨wire, .empty⟩
  else if wire.length < 8 then .error (.truncatedPrefix wire.length)
  else match body.readLE wire.offset 8 with
    | none => .error (.truncatedPrefix wire.length)
    | some word =>
      if word = 2^64 - 1 then .ok ⟨wire, .literal⟩
      else if word ≥ 2^63 then .error (.invalidLengthWord word)
      else .ok ⟨wire, .zstd word⟩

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

def readColumns : Nat → List Field → List FieldNode → List ExpandedBuffer → Except Error (List Column)
  | _, [], [], [] => .ok []
  | index, field :: fields, node :: nodes, buffers => do
    let some (physical, rest) := nextColumn field.type buffers | throw (.column index (.malformed .batchLayout))
    let column ← (Body.readColumn node physical).mapError (.column index)
    let columns ← readColumns (index + 1) fields nodes rest
    return column :: columns
  | index, _, _, _ => .error (.column index (.malformed .batchLayout))

def checkBody (limits : Arrow.Limits) (declared : Nat) (body : KBytes) : Except Arrow.Error Unit :=
  if body.wf = false then .error (.malformed .source)
  else if declared > body.len then .error (.malformed .truncated)
  else if declared ≠ body.len ∨ body.len % 8 ≠ 0 then .error (.malformed .bodyLength)
  else if body.len > limits.bodyBytes then .error (.limit .bodyBytes)
  else .ok ()

def checkExpansion (limit : Nat) (plans : List BufferPlan) : Except Error Unit :=
  let total := (plans.map BufferPlan.expandedLength).sum
  if total > limit then .error (.expansionLimit total limit) else .ok ()

end Internal

/-- Check the entire original layout, cell budget and aggregate expansion
before slicing any payload, decoding any frame or allocating any column. -/
def readBatch (limits : Limits) (schema record body : KBytes) : Except Error Observed := do
  let ipc := limits.observation.ipc
  let fields ← (readSchema ipc schema).mapError .schema
  let metadata ← (readMetadata ipc fields record).mapError .metadata
  (Internal.checkBody ipc metadata.bodyLength body).mapError .body
  let _ ← (validateBatch fields metadata.batch body).mapError .body
  (Body.checkBudget limits.observation fields.length metadata.batch.rowCount).mapError .body
  let plans ← Internal.planBuffers body 0 metadata.batch.buffers
  Internal.checkExpansion limits.expandedBytes plans
  let buffers ← Internal.expandBuffers limits body 0 plans
  let columns ← Internal.readColumns 0 fields metadata.batch.nodes buffers
  return ⟨fields, metadata, buffers, columns⟩

end Silmaril.Formats.Arrow.BodyCompression
