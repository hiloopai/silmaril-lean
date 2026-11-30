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

def Header.Valid (header : Header) : Prop :=
  flagsValid header.flags = true ∧ 0 < header.maximum ∧
    header.sizeBytes.length = (if bit header.flags 3 then 8 else 0) ∧
    header.check = headerChecksum header.descriptor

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

/-- The stored-byte route and the independent raw-block semantics share
one exact framed payload. The initial LZ4 match history is empty. -/
def Frame.Output (frame : Frame) (out : List UInt8) : Prop :=
  match frame.block with
  | none => out = []
  | some block =>
    if block.stored then out = block.payload
    else ∃ raw, Lz4Raw.Wire block.payload raw ∧ Lz4Raw.Denotes none [] raw out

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

def readHeader : (input : List UInt8) →
    Except Error {parsed : Header × List UInt8 // input = parsed.1.bytes ++ parsed.2 ∧ parsed.1.Valid}
  | a :: b :: c :: d :: flags :: bd :: rest => do
    if magicOk : [a, b, c, d] = magic then
      if flagsOk : flagsValid flags = true then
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

def readBody (header : Header) (input : List UInt8) :
    Except Error {parsed : Option Block × List UInt8 //
      input = (parsed.1.map Block.bytes).getD [] ++ endMark ++ parsed.2 ∧
      (∀ block, parsed.1 = some block → block.Valid header)} := do
  let tag ← cut 4 input
  let word := tag.val.1
  if terminal : word = endMark then
    return ⟨(none, tag.val.2), by simpa [← terminal, word] using tag.property.2, fun _ h => nomatch h⟩
  else
    let size := KBytes.leVal word % 2^31
    if bound : size ≤ header.maximum then
      let payload ← cut size tag.val.2
      let checked := if bit header.flags 4 then checksum payload.val.1 else []
      let check ← cut checked.length payload.val.2
      if exact : check.val.1 = checked then
        let marker ← cut 4 check.val.2
        if markerOk : marker.val.1 = endMark then
          let block : Block := ⟨word, payload.val.1, check.val.1⟩
          return ⟨(some block, marker.val.2), by
            change input = (word ++ payload.val.1 ++ check.val.1) ++ endMark ++ marker.val.2
            calc
              input = word ++ tag.val.2 := tag.property.2
              _ = word ++ (payload.val.1 ++ payload.val.2) := congrArg (word ++ ·) payload.property.2
              _ = word ++ (payload.val.1 ++ (check.val.1 ++ check.val.2)) :=
                congrArg (fun tail => word ++ (payload.val.1 ++ tail)) check.property.2
              _ = _ := by
                have tail := marker.property.2.trans (congrArg (· ++ marker.val.2) markerOk)
                simpa [List.append_assoc] using
                  congrArg (fun rest => word ++ (payload.val.1 ++ (check.val.1 ++ rest))) tail,
            fun selected same => by
              cases Option.some.inj same
              exact ⟨tag.property.1, terminal, payload.property.1, payload.property.1 ▸ bound, exact⟩⟩
        else throw .additionalBlock
      else throw .blockChecksum
    else throw .blockSize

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
