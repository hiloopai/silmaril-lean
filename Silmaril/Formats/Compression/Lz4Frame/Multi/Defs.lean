module

public import Silmaril.Formats.Compression.Lz4Frame.Defs
public import Batteries.Data.List.Basic

/-! One exact, bounded LZ4 frame containing independent blocks. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lz4Frame.Multi

structure Bounds extends Lz4Frame.Bounds where
  blockLimit : Nat
  workLimit : Nat
  deriving Repr

inductive Error where
  | frame (cause : Lz4Frame.Error)
  | blockLimit
  | workLimit
  deriving DecidableEq, Repr

/-- Charge a byte for each encoded and decoded byte, and a unit per data block. -/
def Bounds.byteWork (bounds : Bounds) : Nat := bounds.compressedSize + bounds.expectedSize

structure Frame where
  header : Header
  blocks : List Block
  trailer : List UInt8
  deriving Repr

def Frame.bytes (frame : Frame) : List UInt8 :=
  frame.header.bytes ++ frame.blocks.flatMap Block.bytes ++ endMark ++ frame.trailer

def Frame.Encoded (frame : Frame) (input : List UInt8) : Prop :=
  input = frame.bytes ∧ frame.header.Valid ∧
    (∀ block ∈ frame.blocks, block.Valid frame.header) ∧
    frame.trailer.length = (if bit frame.header.flags 2 then 4 else 0)

structure Wire (bounds : Bounds) (input out : List UInt8) : Prop where
  inputLength : input.length = bounds.compressedSize
  inputBound : input.length ≤ bounds.compressedLimit
  outputLength : out.length = bounds.expectedSize
  outputBound : out.length ≤ bounds.outputLimit
  encoded : ∃ (frame : Frame) (pieces : List (List UInt8)),
    frame.Encoded input ∧ frame.header.SizeAgrees bounds.expectedSize ∧
    frame.blocks.length ≤ bounds.blockLimit ∧ bounds.byteWork + frame.blocks.length ≤ bounds.workLimit ∧
    List.Forall₂ (fun block piece => block.Output piece ∧ piece.length ≤ frame.header.maximum)
      frame.blocks pieces ∧
    out = pieces.flatten ∧ frame.trailer = (if bit frame.header.flags 2 then checksum out else [])

/-- The measured read exposes the actual data-block count for downstream budgets. -/
structure CountedWire (bounds : Bounds) (input : List UInt8) (count : Nat) (out : List UInt8) :
    Prop where
  inputLength : input.length = bounds.compressedSize
  inputBound : input.length ≤ bounds.compressedLimit
  outputLength : out.length = bounds.expectedSize
  outputBound : out.length ≤ bounds.outputLimit
  blocks : count ≤ bounds.blockLimit
  work : bounds.byteWork + count ≤ bounds.workLimit
  encoded : ∃ (frame : Frame) (pieces : List (List UInt8)),
    frame.Encoded input ∧ frame.header.SizeAgrees bounds.expectedSize ∧ frame.blocks.length = count ∧
    List.Forall₂ (fun block piece => block.Output piece ∧ piece.length ≤ frame.header.maximum)
      frame.blocks pieces ∧
    out = pieces.flatten ∧ frame.trailer = (if bit frame.header.flags 2 then checksum out else [])

namespace Internal

abbrev Body (header : Header) (fuel : Nat) (input : List UInt8) :=
  {parsed : List Block × List UInt8 //
    input = parsed.1.flatMap Block.bytes ++ endMark ++ parsed.2 ∧
    (∀ block ∈ parsed.1, block.Valid header) ∧ parsed.1.length ≤ fuel}

/-- EndMark does not consume a block allowance. Check fuel before reading a data payload. -/
def readBlocks (header : Header) (exhausted : Error) :
    (fuel : Nat) → (input : List UInt8) → Except Error (Body header fuel input)
  | fuel, input => do
    let tag ← (Lz4Frame.Internal.cut 4 input).mapError .frame
    if terminal : tag.val.1 = endMark then
      return ⟨([], tag.val.2), by simpa [terminal] using tag.property.2, by simp, by simp⟩
    else
      match remaining : fuel with
      | 0 => throw exhausted
      | fuel + 1 =>
        let block ← (Lz4Frame.Internal.readBlock header tag.val.1 tag.val.2 tag.property.1 terminal).mapError
          .frame
        let rest ← readBlocks header exhausted fuel block.val.2
        return ⟨(block.val.1 :: rest.val.1, rest.val.2), by
          have parts := tag.property.2.trans block.property.1
          rw [rest.property.1] at parts
          simpa [List.append_assoc] using parts,
          fun selected member => by
            rcases List.mem_cons.mp member with same | later
            · exact same ▸ block.property.2
            · exact rest.property.2.1 selected later,
          by simpa [remaining] using Nat.succ_le_succ rest.property.2.2⟩

def parse (fuel : Nat) (exhausted : Error) (input : List UInt8) :
    Except Error {frame : Frame // frame.Encoded input ∧ frame.blocks.length ≤ fuel} := do
  let header ← (Lz4Frame.Internal.readHeader input).mapError .frame
  let body ← readBlocks header.val.1 exhausted fuel header.val.2
  let frame : Frame := ⟨header.val.1, body.val.1, body.val.2⟩
  if exact : frame.trailer.length = (if bit frame.header.flags 2 then 4 else 0) then
    return ⟨frame, ⟨header.property.1.trans (by
      simpa [frame, Frame.bytes, List.append_assoc] using congrArg (header.val.1.bytes ++ ·) body.property.1),
      header.property.2, body.property.2.1, exact⟩, body.property.2.2⟩
  else throw (.frame .trailerExtent)

def decodeBlock (cap : Nat) (block : Block) : Except Error (List UInt8) :=
  if block.stored then
    if block.payload.length ≤ cap then .ok block.payload else .error (.frame .contentSize)
  else (Lz4Raw.decodeBounded block.payload.length cap block.payload).mapError (.frame ∘ .raw)

def decodeBlocks (maximum : Nat) : Nat → List Block → Except Error (List (List UInt8))
  | room, [] => if room = 0 then .ok [] else .error (.frame .contentSize)
  | room, block :: rest => do
    let piece ← decodeBlock (min maximum room) block
    let pieces ← decodeBlocks maximum (room - piece.length) rest
    return piece :: pieces

end Internal

/-- Decode the complete frame and return the exact number of data blocks. -/
def decodeCounted (bounds : Bounds) (input : List UInt8) : Except Error (Nat × List UInt8) :=
  if bounds.compressedLimit < bounds.compressedSize then .error (.frame .frameLimit)
  else if bounds.outputLimit < bounds.expectedSize then .error (.frame .outputLimit)
  else if bounds.workLimit < bounds.byteWork then .error .workLimit
  else if Lz4Raw.Internal.hasLength bounds.compressedSize input = false then .error (.frame .extent)
  else do
    let workBlocks := bounds.workLimit - bounds.byteWork
    let fuel := min bounds.blockLimit workBlocks
    let exhausted := if workBlocks < bounds.blockLimit then Error.workLimit else .blockLimit
    let parsed ← Internal.parse fuel exhausted input
    let frame := parsed.val
    if ¬ frame.header.SizeAgrees bounds.expectedSize then .error (.frame .contentSize)
    else do
      let pieces ← Internal.decodeBlocks frame.header.maximum bounds.expectedSize frame.blocks
      let out := pieces.flatten
      if frame.trailer = (if bit frame.header.flags 2 then checksum out else []) then .ok (frame.blocks.length, out)
      else .error (.frame .contentChecksum)

/-- Decode the complete frame to the caller's exact expected size.
Compressed blocks use independent raw histories and the remaining output allowance. -/
def decode (bounds : Bounds) (input : List UInt8) : Except Error (List UInt8) :=
  (decodeCounted bounds input).map Prod.snd

end Silmaril.Formats.Compression.Lz4Frame.Multi
