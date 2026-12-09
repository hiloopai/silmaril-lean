module

public import Silmaril.Formats.Arrow.BodyCompression.CodecEntry.Defs

/-! # Codec entries over a RecordBatch body

This lifts the BUFFER-level seam of `CodecEntry.Defs` to a whole body and to
the codec field of one RecordBatch message.

* `EntryBodyWire entry` relates one body and its ordered descriptors to the
  expanded buffers under one entry. Its body checks, descriptor layout and
  byte budgets are those of `Lz4Frame.BodyWire`. That relation is the
  codec-independent body profile, introduced with the LZ4 reader:
  - the declared body length is the body length, a multiple of 8, within
    `bodyBytes`;
  - at most `buffers` descriptors, in order and without overlap
    (`BuffersFit`);
  - the aggregate wire payload and expanded bytes stay within
    `compressedBytes` and `expandedBytes`, and each buffer's within
    `bufferBytes`.

  Only the payload relation of a compressed buffer comes from the entry.
  `readBodyWith entry` is the checked reader, sharing the preflight
  `Lz4Frame.Internal.prepare` (which carries the reader-only
  `compactSource 32` guard).
* `PlainBodyWire` is the no-compression branch: the same body checks, and each
  buffer is its exact descriptor slice, with no length word.
* `RecordBodyWire collection` dispatches on the RecordBatch `compression`
  slot. An absent slot is the plain branch, read by `readMessage`. A present
  slot names a codec id, and that id must have an entry in the collection;
  the descriptors are then read by `readMetadataWith id`. An id with no entry
  has no witness, and `readRecordBody` rejects it with `unsupportedCodec`.

The ZSTD body reader `BodyCompression.readBuffers` has its own budgets and
frame-work preflight, so it is not `readBodyWith zstdEntry`. The two agree on
the descriptor-list relation and per-buffer expansion (`CodecEntry.Body.Thms`).
Feather V2 whole-file relations still use their fixed codec list. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.BodyCompression

open Silmaril Silmaril.Formats.Arrow

/-- The codec-independent body budgets, shared with the LZ4 body reader. -/
abbrev BodyLimits := Lz4Frame.Limits

/-- A descriptor with its length word, and its expanded bytes. -/
abbrev EntryPlan := Lz4Frame.Plan
abbrev EntryExpanded := Lz4Frame.Expanded

/-- The length word behind a ZSTD reader encoding. -/
def Encoding.lengthPrefix : Encoding → LengthPrefix
  | .empty => .empty
  | .literal => .literal
  | .zstd declared => .compressed declared

/-- A ZSTD reader plan as an entry plan. -/
def BufferPlan.toEntry (plan : BufferPlan) : EntryPlan := ⟨plan.wire, plan.encoding.lengthPrefix⟩

/-- A ZSTD reader buffer as an entry buffer. -/
def ExpandedBuffer.toEntry (buffer : ExpandedBuffer) : EntryExpanded :=
  ⟨buffer.plan.toEntry, buffer.bytes⟩

/-- One body under one codec entry. The fields are those of
`Lz4Frame.BodyWire`, with the entry's buffer relation. -/
structure EntryBodyWire (entry : CodecEntry) (limits : BodyLimits) (declared : Nat)
    (body : KBytes) (wires : List Buffer) (buffers : List EntryExpanded) : Prop where
  source : body.wf = true
  extent : declared = body.len
  aligned : body.len % 8 = 0
  bodyBound : body.len ≤ limits.bodyBytes
  countBound : wires.length ≤ limits.buffers
  layout : BuffersFit body.len 0 wires
  descriptors : buffers.map (·.plan.wire) = wires
  compressedBound : (buffers.map (·.plan.compressedLength)).sum ≤ limits.compressedBytes
  expandedBound : (buffers.map (·.bytes.len)).sum ≤ limits.expandedBytes
  exact : ∀ buffer ∈ buffers,
    EntryBufferWire entry body buffer.plan.wire buffer.plan.lengthPrefix buffer.bytes ∧
      buffer.plan.compressedLength + buffer.bytes.len ≤ limits.bufferBytes

/-- The no-compression branch: each buffer is its descriptor's exact slice. -/
structure PlainBodyWire (limits : BodyLimits) (declared : Nat) (body : KBytes)
    (wires : List Buffer) (buffers : List KBytes) : Prop where
  source : body.wf = true
  extent : declared = body.len
  aligned : body.len % 8 = 0
  bodyBound : body.len ≤ limits.bodyBytes
  countBound : wires.length ≤ limits.buffers
  layout : BuffersFit body.len 0 wires
  exact : buffers = wires.map fun wire => body.slice wire.offset wire.length

/-- The buffers of one record: plain slices, or expanded under a named codec. -/
inductive BodyView where
  | plain (buffers : List KBytes)
  | expanded (codec : Nat) (buffers : List EntryExpanded)

/-- One RecordBatch message and its body, dispatched on the `compression`
slot. A codec id without an entry in `collection` has no constructor. -/
inductive RecordBodyWire (collection : CodecCollection) (limits : BodyLimits)
    (ipc : Arrow.Limits) (fields : List Field) (record body : KBytes) : BodyView → Prop where
  | plain {batch : RecordBatch} {bodyLength : Nat} {buffers : List KBytes} :
      readMessage ipc record = .ok ⟨.recordBatch batch, bodyLength⟩ →
      PlainBodyWire limits bodyLength body batch.buffers buffers →
      RecordBodyWire collection limits ipc fields record body (.plain buffers)
  | entry {codec : Nat} {entry : CodecEntry} {metadata : Metadata}
      {buffers : List EntryExpanded} :
      collection.lookup codec = some entry →
      readMetadataWith codec ipc fields record = .ok metadata →
      EntryBodyWire entry limits metadata.bodyLength body metadata.batch.buffers buffers →
      RecordBodyWire collection limits ipc fields record body (.expanded codec buffers)

/-! ## Checked readers -/

inductive EntryError where
  | prepare (cause : Lz4Frame.Error)
  | decode (index : Nat) (message : String)
  deriving DecidableEq, Repr

inductive RecordError where
  | metadata (cause : MetadataError)
  | plainMetadata (cause : Arrow.Error)
  | notRecordBatch
  | unsupportedCodec (codec : Nat)
  | plainBody (cause : Lz4Frame.Error)
  | body (cause : EntryError)
  deriving DecidableEq, Repr

namespace Internal

def expandAllWith (entry : CodecEntry) (body : KBytes) (index : Nat) :
    List EntryPlan → Except EntryError (List EntryExpanded)
  | [] => .ok []
  | plan :: tail => do
    let bytes ← (expandWith entry body plan.wire plan.lengthPrefix).mapError (.decode index)
    let rest ← expandAllWith entry body (index + 1) tail
    return ⟨plan, bytes⟩ :: rest

end Internal

/-- Check the body, descriptors, length words and budgets before decoding any
payload, then expand each buffer under `entry`. -/
def readBodyWith (entry : CodecEntry) (limits : BodyLimits) (declared : Nat) (body : KBytes)
    (wires : List Buffer) : Except EntryError (List EntryExpanded) := do
  let plans ← (Lz4Frame.Internal.prepare limits declared body wires).mapError .prepare
  Internal.expandAllWith entry body 0 plans

/-- The no-compression branch: the same body checks, then exact slices. -/
def readPlainBody (limits : BodyLimits) (declared : Nat) (body : KBytes)
    (wires : List Buffer) : Except Lz4Frame.Error (List KBytes) :=
  if limits.bodyBytes < body.len then .error (.body (.limit .bodyBytes))
  else if (wires.take (limits.buffers + 1)).length > limits.buffers then
    .error (.descriptorLimit limits.buffers)
  else do
    (Internal.checkBodyExtent declared body.len).mapError .body
    if body.wf = false then .error (.body (.malformed .source))
    else if BuffersFit body.len 0 wires then
      .ok (wires.map fun wire => body.slice wire.offset wire.length)
    else .error (.body (.malformed .batchLayout))

/-- Read the codec slot, then either the plain body or, for an id with an
entry in `collection`, the body under that entry. -/
def readRecordBody (collection : CodecCollection) (limits : BodyLimits) (ipc : Arrow.Limits)
    (fields : List Field) (record body : KBytes) : Except RecordError BodyView := do
  match ← (readBodyCodec ipc record).mapError .metadata with
  | none =>
    let message ← (readMessage ipc record).mapError .plainMetadata
    match message.header with
    | .recordBatch batch =>
      let buffers ← (readPlainBody limits message.bodyLength body batch.buffers).mapError
        .plainBody
      return .plain buffers
    | .schema _ => throw .notRecordBatch
  | some codec =>
    let some entry := collection.lookup codec | throw (.unsupportedCodec codec)
    let metadata ← (readMetadataWith codec ipc fields record).mapError .metadata
    let buffers ← (readBodyWith entry limits metadata.bodyLength body
      metadata.batch.buffers).mapError .body
    return .expanded codec buffers

end Silmaril.Formats.Arrow.BodyCompression
