module

public import Silmaril.Formats.Arrow.BodyCompression.Defs
public import Silmaril.Formats.Compression.Lz4Frame.Defs
public import Silmaril.Prelude.Bytes.Equiv.Defs

/-! Bounded expansion of one Arrow IPC BUFFER/LZ4_FRAME body. The caller
selects the codec and supplies the original descriptors from a RecordBatch or
the RecordBatch nested in a DictionaryBatch. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame


structure Limits where
  bodyBytes : Nat := 64 * 1024 * 1024
  buffers : Nat := 4096
  /-- Wire payload and declared output together for compressed descriptors. -/
  bufferBytes : Nat := 2 * 1024 * 1024
  compressedBytes : Nat := 8 * 1024 * 1024
  expandedBytes : Nat := 64 * 1024 * 1024
  deriving Repr

inductive BufferFailure where
  | extent
  | prefix (cause : BufferError)
  | frame (cause : Compression.Lz4Frame.Error)
  deriving DecidableEq, Repr

inductive Error where
  | body (cause : Arrow.Error)
  | sourceRepresentation
  | descriptorLimit (limit : Nat)
  | descriptor (index : Nat) (cause : BufferFailure)
  | bufferBytesLimit (index charged limit : Nat)
  | compressedBytesLimit (charged limit : Nat)
  | expansionLimit (charged limit : Nat)
  deriving DecidableEq, Repr

structure Plan where
  wire : Buffer
  lengthPrefix : LengthPrefix
  deriving DecidableEq, Repr

def Plan.expandedLength (plan : Plan) : Nat :=
  match plan.lengthPrefix with
  | .empty => 0
  | .literal => plan.wire.length - 8
  | .compressed size => size

def Plan.compressedLength (plan : Plan) : Nat :=
  match plan.lengthPrefix with
  | .compressed _ => (payloadSpan plan.wire).length
  | _ => 0

structure Expanded where
  plan : Plan
  bytes : KBytes

def frameBounds (limits : Limits) (wire : Buffer) (size : Nat) : Compression.Lz4Frame.Bounds :=
  ⟨(payloadSpan wire).length, limits.bufferBytes, size, limits.bufferBytes⟩

/-- The physical descriptor includes the length word. The logical bytes have
their own length and are related to the exact original payload slice. -/
def BufferWire (limits : Limits) (body : KBytes) (expanded : Expanded) : Prop :=
  let plan := expanded.plan
  let wire := plan.wire
  let input := (body.toList.drop (wire.offset + 8)).take (wire.length - 8)
  plan.lengthPrefix.Wire body wire ∧ expanded.bytes.wf = true ∧
  expanded.bytes.len = plan.expandedLength ∧
  match plan.lengthPrefix with
  | .empty => expanded.bytes.toList = []
  | .literal => expanded.bytes.toList = input
  | .compressed size => Compression.Lz4Frame.Wire (frameBounds limits wire size) input expanded.bytes.toList

structure BodyWire (limits : Limits) (declared : Nat) (body : KBytes)
    (wires : List Buffer) (buffers : List Expanded) : Prop where
  source : body.wf = true
  extent : declared = body.len
  aligned : body.len % 8 = 0
  bodyBound : body.len ≤ limits.bodyBytes
  countBound : wires.length ≤ limits.buffers
  layout : BuffersFit body.len 0 wires
  descriptors : buffers.map (·.plan.wire) = wires
  compressedBound : (buffers.map (·.plan.compressedLength)).sum ≤ limits.compressedBytes
  expandedBound : (buffers.map (·.bytes.len)).sum ≤ limits.expandedBytes
  exact : ∀ buffer ∈ buffers, BufferWire limits body buffer ∧
    buffer.plan.compressedLength + buffer.bytes.len ≤ limits.bufferBytes

/-- Two lists of expanded buffers with the same plans and the same logical
bytes, in order. The byte trees may differ (`≈` compares contents). -/
def SameExpanded : List Expanded → List Expanded → Prop
  | [], [] => True
  | buffer :: buffers, buffer' :: buffers' =>
    buffer.plan = buffer'.plan ∧ buffer.bytes ≈ buffer'.bytes ∧ SameExpanded buffers buffers'
  | _, _ => False

/-- The bounded physical layout and length words, before codec expansion. -/
structure PreparedWire (limits : Limits) (declared : Nat) (body : KBytes)
    (wires : List Buffer) (plans : List Plan) : Prop where
  source : body.wf = true
  extent : declared = body.len
  aligned : body.len % 8 = 0
  bodyBound : body.len ≤ limits.bodyBytes
  countBound : wires.length ≤ limits.buffers
  layout : BuffersFit body.len 0 wires
  descriptors : plans.map Plan.wire = wires
  compressedBound : (plans.map Plan.compressedLength).sum ≤ limits.compressedBytes
  expandedBound : (plans.map Plan.expandedLength).sum ≤ limits.expandedBytes
  exact : ∀ plan ∈ plans, plan.lengthPrefix.Wire body plan.wire ∧
    plan.compressedLength + plan.expandedLength ≤ limits.bufferBytes

namespace Internal

def scan (body : KBytes) (index previousEnd : Nat) : List Buffer → Except Error (List Plan)
  | [] => .ok []
  | wire :: rest =>
    if wire.Fits body.len previousEnd then do
      let mode ← (BodyCompression.Internal.readLengthPrefix body wire).mapError
        (fun cause => .descriptor index (.prefix cause))
      let tail ← scan body (index + 1) (wire.offset + wire.length) rest
      return ⟨wire, mode⟩ :: tail
    else .error (.descriptor index .extent)

def checkBufferBytes (limit index : Nat) : List Plan → Except Error Unit
  | [] => .ok ()
  | plan :: tail =>
    let charged := plan.compressedLength + plan.expandedLength
    if limit < charged then .error (.bufferBytesLimit index charged limit)
    else checkBufferBytes limit (index + 1) tail

def expandBuffer (limits : Limits) (body : KBytes) (plan : Plan) :
    Except Compression.Lz4Frame.Error Expanded :=
  match plan.lengthPrefix with
  | .empty => .ok ⟨plan, KBytes.empty⟩
  | .literal => .ok ⟨plan, payload body plan.wire⟩
  | .compressed size => do
    let bytes ← Compression.Lz4Frame.decode (frameBounds limits plan.wire size) (payload body plan.wire).toList
    return ⟨plan, BodyCompression.Internal.pack bytes⟩

def expand (limits : Limits) (body : KBytes) (index : Nat) :
    List Plan → Except Error (List Expanded)
  | [] => .ok []
  | plan :: tail => do
    let buffer ← (expandBuffer limits body plan).mapError (fun cause => .descriptor index (.frame cause))
    let buffers ← expand limits body (index + 1) tail
    return buffer :: buffers

/-- Inspect descriptors and length words without materializing LZ4 payloads. -/
def prepare (limits : Limits) (declared : Nat) (body : KBytes) (wires : List Buffer) :
    Except Error (List Plan) :=
  if limits.bodyBytes < body.len then .error (.body (.limit .bodyBytes))
  else if (wires.take (limits.buffers + 1)).length > limits.buffers then
    .error (.descriptorLimit limits.buffers)
  else do
    (BodyCompression.Internal.checkBodyExtent declared body.len).mapError .body
    if ¬ BodyCompression.Internal.compactSource 32 body then .error .sourceRepresentation
    else if body.wf = false then .error (.body (.malformed .source))
    else do
      let plans ← Internal.scan body 0 0 wires
      Internal.checkBufferBytes limits.bufferBytes 0 plans
      let compressed := (plans.map Plan.compressedLength).sum
      let expanded := (plans.map Plan.expandedLength).sum
      if limits.compressedBytes < compressed then
        .error (.compressedBytesLimit compressed limits.compressedBytes)
      else if limits.expandedBytes < expanded then .error (.expansionLimit expanded limits.expandedBytes)
      else .ok plans

end Internal

/-- Check body and descriptor extents, then preflight all byte budgets before
materializing any LZ4 payload. Descriptor and frame errors carry the ordinal
in the original physical descriptor list. -/
def readBody (limits : Limits) (declared : Nat) (body : KBytes) (wires : List Buffer) :
    Except Error (List Expanded) := do
  let plans ← Internal.prepare limits declared body wires
  Internal.expand limits body 0 plans

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame
