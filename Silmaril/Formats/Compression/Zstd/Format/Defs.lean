module

public import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Defs

/-! # One Zstandard frame: stored bytes to content, with budgets separate

RFC 8878 §3.1.1 (Zstandard frames). Parquet's ZSTD codec (parquet-format
`Compression.md` at `04d56f291ff963e98bc37ab8100e2fc133ff583c`, SHA-256
`548d396d2bf0d78b04ad4a38980764c496b6d986b4baa14ae233fac149d8b243`) refers to
RFC 8878 without further restriction. This module specifies one precise
profile of it:

- **Exactly one standard frame.** RFC 8878 data may consist of several
  concatenated frames, and may include skippable frames (§3.1.2). Neither is
  admitted here.
- **No dictionary.** `Dictionary_ID` must be absent or zero. Parquet has no
  channel that supplies a dictionary.
- **Content checksum.** It is optional. When the descriptor flag is set, the
  4-byte trailer must be the low 32 bits of XXH64 of the content.
- **Frame content size.** When present it must equal the content length.
- **Blocks.** Raw, RLE and compressed blocks use the existing relational block
  wire with stateful Huffman literals and sequence execution
  (`CheckedFrame.Huffman.BlocksWire`).

`HeaderWire` states the frame header (§3.1.1.1) as a grammar over its exact
bytes, without the `parseHeader` function.

The block wire is parameterized by bounds. They split as follows:

- The Huffman profile `rfcTree` is fixed at the RFC 8878 §4.2.1 bounds:
  `Max_Number_of_Bits` 11, at most 256 symbols, and a tree-description byte
  cap of 128. That cap covers every description the RFC allows: FSE-compressed
  weights take fewer than 128 bytes, and direct weights at most 65. It is part
  of the format, and the existing Parquet ZSTD page profile uses the same
  value.
- The output budget and the per-block command budget are pure resource bounds.
  `Admitted budget` states the frame under a given budget, and `Decodes` holds
  when some finite budget admits it.

No reader function appears in these definitions. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Zstd.Format

open CompressedBlock.Huffman (State)

/-- RFC 8878 §4.2.1 Huffman bounds, as used by the existing Parquet ZSTD profile. -/
def rfcTree : Huffman.TreeDescription.Limits := ⟨128, ⟨256, 11⟩⟩

/-- §3.1.1.1 frame header: the descriptor byte, the optional window
descriptor, and the dictionary ID and frame content size fields, little-endian. -/
def HeaderWire (bytes : List UInt8) (header : Header) : Prop :=
  ∃ (descriptor : UInt8) (window did fcs : List UInt8),
    let d := descriptor.toNat
    let single := d / 32 % 2 = 1
    let fcsSize := fcsFieldSize (d / 64) single
    let contentSize : Option Nat :=
      if fcsSize = 0 then none
      else if fcsSize = 2 then some (Xxh64.leNat fcs + 256) else some (Xxh64.leNat fcs)
    bytes = descriptor :: (window ++ did ++ fcs) ∧
      d / 8 % 2 = 0 ∧
      (if single then window = [] else window.length = 1) ∧
      did.length = didFieldSize (d % 4) ∧ fcs.length = fcsSize ∧
      header = ⟨(match window with
          | [w] => windowSize w
          | _ => contentSize.getD 0),
        single, d / 4 % 2 = 1, Xxh64.leNat did, contentSize⟩

/-- Budgets for the block wire. They are resource bounds, not format. -/
structure Budget where
  output : Nat
  commandsPerBlock : Nat

/-- One frame under a budget: magic, header, blocks consuming everything up to
the trailer, content size, and the optional content checksum. -/
def Admitted (budget : Budget) (stored content : List UInt8) (header : Header) : Prop :=
  ∃ headerBytes blocks chunks trailer final,
    stored = magic ++ headerBytes ++ blocks ∧ HeaderWire headerBytes header ∧
    header.dictionaryId = 0 ∧
    CheckedFrame.Huffman.BlocksWire header budget.commandsPerBlock budget.output
      (State.initial rfcTree) blocks chunks trailer final ∧
    final.block.Valid header.windowSize ∧ chunks.flatten = content ∧
    (∀ n, header.contentSize = some n → content.length = n) ∧
    trailer = (if header.checksum then contentChecksum content else [])

/-- The stored bytes are one frame with this content, under some finite budget. -/
def Decodes (stored content : List UInt8) : Prop :=
  ∃ budget header, Admitted budget stored content header

end Silmaril.Formats.Compression.Zstd.Format
