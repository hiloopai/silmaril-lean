module

public import Silmaril.Formats.Compression.Lz4Raw.Defs
public import Silmaril.Formats.Compression.XxHash.Defs
public import Silmaril.Prelude.Bytes.Digits.Defs

/-! Exact LZ4 frame envelopes for an empty frame or one independent block.
The caller supplies the full frame extent and exact decoded size. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lz4Frame

abbrev Bounds := Lz4Raw.Bounds

inductive Error where
  | frameLimit
  | outputLimit
  | extent
  | truncated
  | magic
  | flags
  | blockDescriptor
  | headerChecksum
  | blockSize
  | blockChecksum
  | additionalBlock
  | trailerExtent
  | contentSize
  | contentChecksum
  | raw (cause : Lz4Raw.Error)
  deriving DecidableEq, Repr

def magic : List UInt8 := [0x04, 0x22, 0x4d, 0x18]
def endMark : List UInt8 := [0, 0, 0, 0]

def bit (byte : UInt8) (position : Nat) : Bool := byte.toNat / 2^position % 2 == 1

def flagsValid (flags : UInt8) : Bool :=
  flags.toNat / 64 == 1 && bit flags 5 && flags.toNat % 4 == 0

def blockMaximum : UInt8 → Nat
  | 0x40 => 64 * 1024
  | 0x50 => 256 * 1024
  | 0x60 => 1024 * 1024
  | 0x70 => 4 * 1024 * 1024
  | _ => 0

def checksum (bytes : List UInt8) : List UInt8 :=
  KBytes.unpack 4 (XxHash.xxh32 0 bytes).toNat

def headerChecksum (descriptor : List UInt8) : UInt8 :=
  UInt8.ofNat ((XxHash.xxh32 0 descriptor).toNat / 256 % 256)

structure Header where
  flags : UInt8
  blockDescriptor : UInt8
  sizeBytes : List UInt8
  check : UInt8
  deriving Repr

def Header.descriptor (header : Header) : List UInt8 :=
  header.flags :: header.blockDescriptor :: header.sizeBytes

def Header.bytes (header : Header) : List UInt8 :=
  magic ++ header.descriptor ++ [header.check]

def Header.maximum (header : Header) : Nat := blockMaximum header.blockDescriptor

def Header.ValidWith (valid : UInt8 → Bool) (header : Header) : Prop :=
  valid header.flags = true ∧ 0 < header.maximum ∧
    header.sizeBytes.length = (if bit header.flags 3 then 8 else 0) ∧
    header.check = headerChecksum header.descriptor

def Header.Valid (header : Header) : Prop := Header.ValidWith flagsValid header

def Header.SizeAgrees (header : Header) (expected : Nat) : Prop :=
  bit header.flags 3 = true → KBytes.leVal header.sizeBytes = expected

instance (header : Header) (expected : Nat) : Decidable (header.SizeAgrees expected) := by
  unfold Header.SizeAgrees
  infer_instance

structure Block where
  sizeWord : List UInt8
  payload : List UInt8
  check : List UInt8
  deriving Repr

def Block.bytes (block : Block) : List UInt8 := block.sizeWord ++ block.payload ++ block.check

def Block.stored (block : Block) : Bool := KBytes.leVal block.sizeWord ≥ 2^31

def Block.Valid (header : Header) (block : Block) : Prop :=
  block.sizeWord.length = 4 ∧ block.sizeWord ≠ endMark ∧
    block.payload.length = KBytes.leVal block.sizeWord % 2^31 ∧
    block.payload.length ≤ header.maximum ∧
    block.check = (if bit header.flags 4 then checksum block.payload else [])

structure Frame where
  header : Header
  block : Option Block
  trailer : List UInt8
  deriving Repr

def Frame.bytes (frame : Frame) : List UInt8 :=
  frame.header.bytes ++ (frame.block.map Block.bytes).getD [] ++ endMark ++ frame.trailer

def Frame.Encoded (input : List UInt8) (frame : Frame) : Prop :=
  input = frame.bytes ∧ frame.header.Valid ∧
    (∀ block, frame.block = some block → block.Valid frame.header) ∧
    frame.trailer.length = (if bit frame.header.flags 2 then 4 else 0)

/-- Stored bytes pass through, while a compressed block starts with empty history. -/
def Block.Output (block : Block) (out : List UInt8) : Prop :=
  if block.stored then out = block.payload
  else ∃ raw, Lz4Raw.Wire block.payload raw ∧ Lz4Raw.Denotes none [] raw out

def Frame.Output (frame : Frame) (out : List UInt8) : Prop :=
  match frame.block with
  | none => out = []
  | some block => block.Output out

structure Wire (bounds : Bounds) (input out : List UInt8) : Prop where
  frameLength : input.length = bounds.compressedSize
  frameBound : input.length ≤ bounds.compressedLimit
  outputLength : out.length = bounds.expectedSize
  outputBound : out.length ≤ bounds.outputLimit
  encoded : ∃ (frame : Frame), frame.Encoded input ∧ frame.header.SizeAgrees bounds.expectedSize ∧
    out.length ≤ frame.header.maximum ∧ frame.Output out ∧
    frame.trailer = (if bit frame.header.flags 2 then checksum out else [])

namespace Internal

def cut (count : Nat) (input : List UInt8) :
    Except Error {parts : List UInt8 × List UInt8 // parts.1.length = count ∧ input = parts.1 ++ parts.2} :=
  let front := input.take count
  if exact : front.length = count then
    .ok ⟨(front, input.drop count), exact, (List.take_append_drop count input).symm⟩
  else .error .truncated

def readHeaderWith (valid : UInt8 → Bool) : (input : List UInt8) →
    Except Error {parsed : Header × List UInt8 //
      input = parsed.1.bytes ++ parsed.2 ∧ Header.ValidWith valid parsed.1}
  | a :: b :: c :: d :: flags :: bd :: rest => do
    if magicOk : [a, b, c, d] = magic then
      if flagsOk : valid flags = true then
        if bdOk : 0 < blockMaximum bd then
          let size ← cut (if bit flags 3 then 8 else 0) rest
          match suffix : size.val.2 with
          | [] => throw .truncated
          | hc :: tail =>
            let header : Header := ⟨flags, bd, size.val.1, hc⟩
            if hcOk : hc = headerChecksum header.descriptor then
              return ⟨(header, tail), by
                have parts := size.property.2
                rw [suffix] at parts
                simpa [header, Header.bytes, Header.descriptor, ← magicOk, List.append_assoc] using
                  congrArg (fun remaining => a :: b :: c :: d :: flags :: bd :: remaining) parts,
                ⟨flagsOk, bdOk, size.property.1, hcOk⟩⟩
            else throw .headerChecksum
        else throw .blockDescriptor
      else throw .flags
    else throw .magic
  | _ => .error .truncated

def readHeader : (input : List UInt8) →
    Except Error {parsed : Header × List UInt8 // input = parsed.1.bytes ++ parsed.2 ∧ parsed.1.Valid} :=
  readHeaderWith flagsValid

/-- Read one nonterminal size word's payload and its optional checksum. -/
def readBlock (header : Header) (word tail : List UInt8) (width : word.length = 4)
    (nonterminal : word ≠ endMark) :
    Except Error {parsed : Block × List UInt8 //
      word ++ tail = parsed.1.bytes ++ parsed.2 ∧ parsed.1.Valid header} := do
  let size := KBytes.leVal word % 2^31
  if bound : size ≤ header.maximum then
    let payload ← cut size tail
    let checked := if bit header.flags 4 then checksum payload.val.1 else []
    let check ← cut checked.length payload.val.2
    if exact : check.val.1 = checked then
      let block : Block := ⟨word, payload.val.1, check.val.1⟩
      return ⟨(block, check.val.2), by
        have parts := payload.property.2.trans (congrArg (payload.val.1 ++ ·) check.property.2)
        simpa [block, Block.bytes, List.append_assoc] using congrArg (word ++ ·) parts,
        ⟨width, nonterminal, payload.property.1, by simpa [block, payload.property.1] using bound, exact⟩⟩
    else throw .blockChecksum
  else throw .blockSize

def readBody (header : Header) (input : List UInt8) :
    Except Error {parsed : Option Block × List UInt8 //
      input = (parsed.1.map Block.bytes).getD [] ++ endMark ++ parsed.2 ∧
      (∀ block, parsed.1 = some block → block.Valid header)} := do
  let tag ← cut 4 input
  let word := tag.val.1
  if terminal : word = endMark then
    return ⟨(none, tag.val.2), by simpa [← terminal, word] using tag.property.2, fun _ h => nomatch h⟩
  else
    let block ← readBlock header word tag.val.2 tag.property.1 terminal
    let marker ← cut 4 block.val.2
    if markerOk : marker.val.1 = endMark then
      return ⟨(some block.val.1, marker.val.2), by
        have parts := tag.property.2.trans block.property.1
        rw [marker.property.2, markerOk] at parts
        simpa [List.append_assoc] using parts,
        fun selected same => by cases Option.some.inj same; exact block.property.2⟩
    else throw .additionalBlock

def parse (input : List UInt8) : Except Error {frame : Frame // frame.Encoded input} := do
  let header ← readHeader input
  let body ← readBody header.val.1 header.val.2
  let frame : Frame := ⟨header.val.1, body.val.1, body.val.2⟩
  let width := if bit frame.header.flags 2 then 4 else 0
  -- The only bytes after the EndMark are the optional four-byte checksum.
  if exact : frame.trailer.length = width then
    return ⟨frame, by
      exact header.property.1.trans
        (by simpa [frame, Frame.bytes, List.append_assoc] using congrArg (header.val.1.bytes ++ ·) body.property.1),
      header.property.2, body.property.2, exact⟩
  else throw .trailerExtent

def decodeBlock (bounds : Bounds) (frame : Frame) : Except Error (List UInt8) :=
  match frame.block with
  | none => if bounds.expectedSize = 0 then .ok [] else .error .contentSize
  | some block =>
    if block.stored then
      if block.payload.length = bounds.expectedSize then .ok block.payload else .error .contentSize
    else
      (Lz4Raw.decode { bounds with compressedSize := block.payload.length } block.payload).mapError .raw

end Internal

/-- Parse one exact dictionary-free, independent LZ4 frame under caller
limits, then reuse the checked raw decoder for its compressed block. -/
def decode (bounds : Bounds) (input : List UInt8) : Except Error (List UInt8) :=
  if bounds.compressedLimit < bounds.compressedSize then .error .frameLimit
  else if bounds.outputLimit < bounds.expectedSize then .error .outputLimit
  else if Lz4Raw.Internal.hasLength bounds.compressedSize input = false then .error .extent
  else do
    let frame ← Internal.parse input
    if ¬ frame.val.header.SizeAgrees bounds.expectedSize then .error .contentSize
    else if frame.val.header.maximum < bounds.expectedSize then .error .blockSize
    else do
      let out ← Internal.decodeBlock bounds frame.val
      if frame.val.trailer = (if bit frame.val.header.flags 2 then checksum out else []) then
        .ok out
      else .error .contentChecksum

end Silmaril.Formats.Compression.Lz4Frame
