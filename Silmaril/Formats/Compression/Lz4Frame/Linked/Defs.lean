module

public import Silmaril.Formats.Compression.Lz4Raw.History.Defs
public import Silmaril.Formats.Compression.Lz4Frame.Multi.Defs

/-! Exact bounded dictionary-free LZ4 frame with linked block history. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lz4Frame.Linked

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Lz4Frame
open Silmaril.Formats.Compression.Lz4Frame.Multi

abbrev Bounds := Multi.Bounds

inductive Error where
  | frame (cause : Lz4Frame.Error)
  | blockLimit
  | workLimit
  | history (cause : Lz4Raw.History.Error)
  deriving DecidableEq, Repr

structure Frame where
  header : Header
  blocks : List Block
  trailer : List UInt8
  deriving Repr

def linkedFlagsValid (flags : UInt8) : Bool :=
  flags.toNat / 64 == 1 && bit flags 5 = false && flags.toNat % 4 == 0

def Frame.bytes (frame : Frame) : List UInt8 :=
  frame.header.bytes ++ frame.blocks.flatMap Block.bytes ++ endMark ++ frame.trailer

def Frame.Encoded (input : List UInt8) (frame : Frame) : Prop :=
  input = frame.bytes ∧ Header.ValidWith linkedFlagsValid frame.header ∧
    (∀ block ∈ frame.blocks, block.Valid frame.header) ∧
    frame.trailer.length = (if bit frame.header.flags 2 then 4 else 0)

def parseWith (fuel : Nat) (exhausted : Error) (input : List UInt8) :
    Except Error {frame : Frame // frame.Encoded input} := do
  let header ← (Lz4Frame.Internal.readHeaderWith linkedFlagsValid input).mapError .frame
  if linkedFlagsValid header.val.1.flags = false then throw (.frame .flags)
  let body ← (Multi.Internal.readBlocks header.val.1 (match exhausted with
    | .blockLimit => Multi.Error.blockLimit
    | .workLimit => Multi.Error.workLimit
    | _ => Multi.Error.blockLimit) fuel header.val.2).mapError (fun e =>
    match e with
    | .frame cause => .frame cause
    | .blockLimit => .blockLimit
    | .workLimit => .workLimit)
  let frame : Frame := ⟨header.val.1, body.val.1, body.val.2⟩
  if exact : frame.trailer.length = (if bit frame.header.flags 2 then 4 else 0) then
    return ⟨frame, by
      refine ⟨?_, header.property.2, body.property.2.1, exact⟩
      simpa [frame, Frame.bytes, List.append_assoc] using
        header.property.1.trans (congrArg (header.val.1.bytes ++ ·) body.property.1)⟩
  else throw (.frame .trailerExtent)

def parse (fuel : Nat) (input : List UInt8) := parseWith fuel .blockLimit input

def decodeBlock (history : List UInt8) (room : Nat) (block : Block) : Except Error (List UInt8) :=
  if block.stored then
    if block.payload.length ≤ room then .ok block.payload
    else .error (.frame .contentSize)
  else
    (Lz4Raw.History.decodeBounded history block.payload.length room block.payload).mapError .history

def decodeBlocks : List UInt8 → Nat → List Block → Except Error (List (List UInt8))
  | _, room, [] => if room = 0 then .ok [] else .error (.frame .contentSize)
  | history, room, block :: rest => do
    let piece ← decodeBlock history room block
    if piece.length ≤ room then
      let next ← decodeBlocks (Lz4Raw.History.advance history piece) (room - piece.length) rest
      return piece :: next
    else .error (.frame .contentSize)

def decodeCounted (bounds : Bounds) (input : List UInt8) :
    Except Error (Nat × List UInt8) := do
  if bounds.compressedLimit < bounds.compressedSize then throw (.frame .frameLimit)
  if bounds.outputLimit < bounds.expectedSize then throw (.frame .outputLimit)
  if bounds.workLimit < bounds.byteWork then throw .workLimit
  if Lz4Raw.Internal.hasLength bounds.compressedSize input = false then throw (.frame .extent)
  let workBlocks := bounds.workLimit - bounds.byteWork
  let fuel := min bounds.blockLimit workBlocks
  let exhausted := if workBlocks < bounds.blockLimit then .workLimit else .blockLimit
  let parsed ← parseWith fuel exhausted input
  let frame := parsed.val
  if frame.blocks.length > bounds.blockLimit then throw .blockLimit
  let pieces ← decodeBlocks [] bounds.expectedSize frame.blocks
  let out := pieces.flatten
  if out.length ≠ bounds.expectedSize then throw (.frame .contentSize)
  if frame.trailer ≠ (if bit frame.header.flags 2 then checksum out else []) then throw (.frame .contentChecksum)
  if bounds.byteWork + frame.blocks.length > bounds.workLimit then throw .workLimit
  return (frame.blocks.length, out)

def decode (bounds : Bounds) (input : List UInt8) : Except Error (List UInt8) :=
  (decodeCounted bounds input).map Prod.snd

end Silmaril.Formats.Compression.Lz4Frame.Linked
