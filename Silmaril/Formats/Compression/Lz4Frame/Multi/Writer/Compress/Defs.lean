module

public import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Defs
public import Silmaril.Formats.Compression.Lz4Raw.Run.Defs

/-! Independent 64 KiB LZ4 blocks with a measured distance-one run choice. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress

def defaultLimits : Limits := { workLimit := 640 * 1024 * 1024 }

abbrev Error := Writer.Error

/-- Reserve source conversion, fixed-size partitioning, and run selection. -/
def planningWork (size : Nat) : Nat := 8 * (size + blockCount size)

/-- Charge the plan and the byte and block passes for assembly and validation once. -/
def work (size encoded : Nat) : Nat :=
  planningWork size + 32 * (encoded + size + blockCount size)

/-- Check source quotas before converting the array or scanning its contents. -/
def preflightSource (limits : Limits) (size : Nat) : Except Error Unit := do
  if size ≥ 2^64 then throw .contentSize
  if size > limits.outputLimit then throw .outputLimit
  if blockCount size > limits.blockLimit then throw .blockLimit
  if 23 + 8 * blockCount size > limits.compressedLimit then throw .frameLimit
  if planningWork size > limits.workLimit then throw .workLimit

def readerBounds (limits : Limits) (size encoded : Nat) : Multi.Bounds :=
  ⟨⟨encoded, limits.compressedLimit, size, limits.outputLimit⟩, limits.blockLimit, limits.workLimit⟩

namespace Internal

structure Chunk where
  source : List UInt8
  run : Option UInt8

def Chunk.encodedSize (chunk : Chunk) : Nat :=
  if chunk.run.isSome then Lz4Raw.Run.encodedSize chunk.source.length else chunk.source.length

/-- Record the choice and retain the source slice. No encoded payload is allocated. -/
def choose (source : List UInt8) : Chunk :=
  let run := match source with
    | [] => none
    | byte :: tail =>
      let count := source.length
      if 13 ≤ count ∧ Lz4Raw.Run.encodedSize count < count ∧ tail.all (· == byte) = true then
        some byte
      else none
  ⟨source, run⟩

def cuts : Nat → List UInt8 → List Chunk
  | 0, _ => []
  | count + 1, bytes =>
    let (front, rest) := bytes.splitAt blockSize
    choose front :: cuts count rest

def frameSize (chunks : List Chunk) : Nat :=
  23 + (chunks.map fun chunk => 8 + chunk.encodedSize).sum

def Chunk.block (chunk : Chunk) : Block :=
  match chunk.run with
  | none => Writer.Internal.storedBlock chunk.source
  | some byte =>
    let payload := Lz4Raw.Run.encode byte chunk.source.length
    ⟨KBytes.unpack 4 payload.length, payload, checksum payload⟩

def assemble (size : Nat) (chunks : List Chunk) (bytes : List UInt8) : Multi.Frame :=
  ⟨Writer.Internal.header size, chunks.map Chunk.block, checksum bytes⟩

end Internal

/-- Retain measured source cuts so a carrier can choose its representation
and check aggregate quotas before allocating any encoded payloads. -/
structure Prepared (input : ByteArray) where
  source : List UInt8
  chunks : List Internal.Chunk
  source_exact : source = input.data.toList
  cuts_exact : chunks = Internal.cuts (blockCount input.size) source

def prepare (input : ByteArray) : Prepared input :=
  let source := input.data.toList
  ⟨source, Internal.cuts (blockCount input.size) source, rfl, rfl⟩

def Prepared.encodedSize {input : ByteArray} (plan : Prepared input) : Nat :=
  Internal.frameSize plan.chunks

def Expands (block : Block) (source : List UInt8) : Prop :=
  if block.stored then block.payload = source else
    block.payload.length < source.length ∧
    Lz4Raw.decodeBounded block.payload.length source.length block.payload = .ok source

/-- The encoded block has the original framing, and expands independently to
the source slice. Compressed payloads must be strictly smaller than the slice. -/
structure BlockWire (header : Header) (block : Block) (source : List UInt8) : Prop where
  valid : block.Valid header
  nonempty : 0 < source.length
  expands : Expands block source

/-- Each original 64 KiB source cut is accounted for at its corresponding
wire block. The last block may be short and empty input has zero blocks. -/
def BlocksWire (header : Header) : List Block → List UInt8 → Prop
  | [], source => source = []
  | block :: rest, source =>
    BlockWire header block (source.take blockSize) ∧ BlocksWire header rest (source.drop blockSize)

structure Readback (limits : Limits) (input : ByteArray) (wire : List UInt8) : Prop where
  decoded : ∃ encoded, work input.size encoded ≤ limits.workLimit ∧
    Multi.decodeCounted (readerBounds limits input.size encoded) wire =
      .ok (blockCount input.size, input.data.toList)
  layout : ∃ frame : Multi.Frame, wire = frame.bytes ∧
    frame.header = Writer.Internal.header input.size ∧
    frame.trailer = checksum input.data.toList ∧
    BlocksWire frame.header frame.blocks input.data.toList

namespace Internal

def validDecidable (header : Header) (block : Block) : Decidable (block.Valid header) := by
  unfold Block.Valid
  infer_instance

def certifyExpansion (block : Block) (source : List UInt8) :
    Except Error (PLift (Expands block source)) :=
  if stored : block.stored = true then
    if exact : block.payload = source then
      .ok ⟨by simpa only [Expands, stored, ite_true] using exact⟩
    else .error .readbackMismatch
  else if shrinks : block.payload.length < source.length then
    match decoded : Lz4Raw.decodeBounded block.payload.length source.length block.payload with
    | .error cause => .error (.readback (.frame (.raw cause)))
    | .ok actual =>
      if exact : actual = source then
        .ok ⟨by simp only [Expands, stored]; exact ⟨shrinks, exact ▸ decoded⟩⟩
      else .error .readbackMismatch
  else .error .readbackMismatch

/-- Check each physical block against its original source cut. The independent
reader also validates the final assembled frame under the original caps. -/
def certifyBlocks (header : Header) : (blocks : List Block) → (source : List UInt8) →
    Except Error (PLift (BlocksWire header blocks source))
  | [], source =>
    if exact : source = [] then .ok ⟨exact⟩ else .error .readbackMismatch
  | block :: rest, input => do
    let source := input.take blockSize
    if nonempty : 0 < source.length then
      match validDecidable header block with
      | .isTrue valid =>
        let expands ← certifyExpansion block source
        let tail ← certifyBlocks header rest (input.drop blockSize)
        return ⟨⟨⟨valid, nonempty, expands.down⟩, tail.down⟩⟩
      | .isFalse _ => throw .readbackMismatch
    else throw .readbackMismatch

def emitPreparedChecked (limits : Limits) (input : ByteArray) (plan : Prepared input) :
    Except Error {wire : List UInt8 // Readback limits input wire} := do
  preflightSource limits input.size
  let count := blockCount input.size
  let encoded := plan.encodedSize
  if encoded > limits.compressedLimit then throw .frameLimit
  if admitted : work input.size encoded ≤ limits.workLimit then
    let frame := assemble input.size plan.chunks plan.source
    let blocks ← certifyBlocks frame.header frame.blocks plan.source
    let wire := frame.bytes
    match checked : Multi.decodeCounted (readerBounds limits input.size encoded) wire with
    | .error cause => throw (.readback cause)
    | .ok actual =>
      if exact : actual == (count, plan.source) then
        return ⟨wire, ⟨⟨encoded, admitted, by
          rw [← plan.source_exact]
          exact (beq_iff_eq.mp exact) ▸ checked⟩,
          ⟨frame, rfl, rfl, congrArg checksum plan.source_exact, plan.source_exact ▸ blocks.down⟩⟩⟩
      else throw .readbackMismatch
  else throw .workLimit

def emitChecked (limits : Limits) (input : ByteArray) :
    Except Error {wire : List UInt8 // Readback limits input wire} := do
  preflightSource limits input.size
  emitPreparedChecked limits input (prepare input)

end Internal

/-- Emit an admitted prepared frame using the same checks as the array entry point. -/
def emitPrepared (limits : Limits) {input : ByteArray} (plan : Prepared input) :
    Except Error (List UInt8) :=
  (Internal.emitPreparedChecked limits input plan).map Subtype.val

/-- Use a distance-one run only when it shrinks the block, otherwise store it. -/
def emit (limits : Limits) (input : ByteArray) : Except Error (List UInt8) :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress
