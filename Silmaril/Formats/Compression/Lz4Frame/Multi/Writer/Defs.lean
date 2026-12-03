module

public import Silmaril.Formats.Compression.Lz4Frame.Multi.Defs

/-! One bounded independent LZ4 frame with canonical 64 KiB stored blocks. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lz4Frame.Multi.Writer

/-- All limits are inclusive. -/
structure Limits where
  compressedLimit : Nat := 9 * 1024 * 1024
  outputLimit : Nat := 8 * 1024 * 1024
  blockLimit : Nat := 128
  workLimit : Nat := 288 * 1024 * 1024
  deriving Repr

inductive Error where
  | contentSize
  | outputLimit
  | blockLimit
  | frameLimit
  | workLimit
  | readback (cause : Multi.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

def blockDescriptor : UInt8 := 0x40

def blockSize : Nat := blockMaximum blockDescriptor

def blockCount (size : Nat) : Nat := (size + blockSize - 1) / blockSize

/-- Fifteen header bytes, eight framing bytes per block, EndMark and content checksum. -/
def frameSize (size : Nat) : Nat := 23 + size + 8 * blockCount size

/-- Conservative byte and block pass allowance for assembly and checked readback. -/
def work (size : Nat) : Nat := 16 * (frameSize size + size + blockCount size)

/-- Measure and admit from the source size alone. The same caps go to the reader. -/
def preflight (limits : Limits) (size : Nat) : Except Error Bounds := do
  if size ≥ 2^64 then throw .contentSize
  if size > limits.outputLimit then throw .outputLimit
  if blockCount size > limits.blockLimit then throw .blockLimit
  if frameSize size > limits.compressedLimit then throw .frameLimit
  if work size > limits.workLimit then throw .workLimit
  return ⟨⟨frameSize size, limits.compressedLimit, size, limits.outputLimit⟩,
    limits.blockLimit, limits.workLimit⟩

namespace Internal

/-- V1, independent blocks, exact content size, and both optional checksums. -/
def header (size : Nat) : Header :=
  let sizeBytes := KBytes.unpack 8 size
  ⟨0x7c, blockDescriptor, sizeBytes, headerChecksum (0x7c :: blockDescriptor :: sizeBytes)⟩

def storedBlock (payload : List UInt8) : Block :=
  ⟨KBytes.unpack 4 (2^31 + payload.length), payload, checksum payload⟩

def storedBlocks : Nat → List UInt8 → List Block
  | 0, _ => []
  | count + 1, input =>
    let (front, rest) := input.splitAt blockSize
    storedBlock front :: storedBlocks count rest

def frame (size : Nat) (input : List UInt8) : Frame :=
  ⟨header size, storedBlocks (blockCount size) input, checksum input⟩

end Internal

/-- Ordered source slices determine the original size words, payloads and
checksums. The base case exhausts the source. A final short block uses the
remaining bytes and an empty source has no blocks. -/
def StoredBlocks : List Block → List UInt8 → Prop
  | [], input => input = []
  | block :: rest, input =>
    let payload := input.take blockSize
    0 < payload.length ∧
    block.sizeWord = KBytes.unpack 4 (2^31 + payload.length) ∧
    block.payload = payload ∧ block.check = checksum payload ∧
    StoredBlocks rest (input.drop blockSize)

structure Readback (limits : Limits) (input : ByteArray) (wire : List UInt8) : Prop where
  canonical : wire = (Internal.frame input.size input.data.toList).bytes
  decoded : ∃ bounds, preflight limits input.size = .ok bounds ∧
    Multi.decodeCounted bounds wire = .ok (blockCount input.size, input.data.toList)

namespace Internal

def emitChecked (limits : Limits) (input : ByteArray) :
    Except Error {wire : List UInt8 // Readback limits input wire} :=
  match admitted : preflight limits input.size with
  | .error cause => .error cause
  | .ok bounds =>
    let bytes := input.data.toList
    let wire := (frame input.size bytes).bytes
    match checked : Multi.decodeCounted bounds wire with
    | .error cause => .error (.readback cause)
    | .ok output =>
      if exact : output == (blockCount input.size, bytes) then
        .ok ⟨wire, rfl, bounds, admitted, (beq_iff_eq.mp exact) ▸ checked⟩
      else .error .readbackMismatch

end Internal

/-- Emit exactly one complete frame and check it with the public independent reader. -/
def emit (limits : Limits) (input : ByteArray) : Except Error (List UInt8) :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Compression.Lz4Frame.Multi.Writer
