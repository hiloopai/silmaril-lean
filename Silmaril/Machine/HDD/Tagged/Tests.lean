module

import Silmaril.Machine.HDD.Tagged.Thms

/-! # A page-grid image as a token tree

Four 4-byte pages (`pageLog = 2`, `height = 2`), logical length 10:

```
page      0              1 (zero)      2                3 (zero)
bytes     01 02 03 04 | 00 00 00 00 | 09 0a ff* ..   | ..
tokens    [  a   ][   b    ][     c      ]
```

Token `b` straddles pages 0 and 1, token `c` straddles the sparse zero page 1 and page 2.
Byte `ff*` lies past EOF: it is physical, but `Denotes` ignores it, clipped reads never
return it and padded reads replace it with zero.
-/

namespace Silmaril.Machine.HDD.Tagged.Tests

open Silmaril.Machine.HDD

private def p0 : Sector 2 := PackedNat.ofNatLt 0x04030201 (by decide)
private def p2 : Sector 2 := PackedNat.ofNatLt 0xff000a09 (by decide)

/-- The sparse image. -/
def image : File 2 :=
  ⟨2, 10, .branch (.branch (.leaf p0) .zero) (.branch (.leaf p2) .zero), by decide⟩

inductive Tag where
  | file | header | a | b | c
  deriving DecidableEq, Repr

/-- The token tree: widths 3, 3, 4 on no grid. -/
def tokens : TBytes Tag 10 :=
  .node .file
    (.node .header (.leaf .a 3 0x030201 (by decide)) (.leaf .b 3 0x000004 (by decide)))
    (.leaf .c 4 0x0a090000 (by decide))

theorem image_denotes : image.Denotes tokens := File.denotes_of_check (w := 4096) (by decide)

example : tokens.leafSpans 0 = [⟨0, 3⟩, ⟨3, 3⟩, ⟨6, 4⟩] := by decide

/-- The straddling token `c`, as a reusable relative definition. -/
def tokC : TBytes Tag 4 := .leaf .c 4 0x0a090000 (by decide)

theorem tokC_placed : TBytes.Placed tokens.bytes 6 tokC := ⟨by decide, by decide⟩

/-- Reading the straddling token from the sparse image. -/
theorem read_tokC : (image.readRange 6 4).toList = tokC.bytes :=
  image_denotes.toList_readRange_placed tokC_placed

/-- EOF clipping, tail padding and sparse zeros, from the general laws. -/
example : (image.readRange 8 4).toList = [9, 10] := by
  rw [image_denotes.toList_readRange]; decide
example : (image.readPadded 8 4).toList = [9, 10, 0, 0] := by
  rw [image_denotes.toList_readPadded]; decide
example : image.readByte 11 = 0 ∧ image.readByte 5 = 0 ∧ image.readByte 9 = 10 := by
  simp only [image_denotes.readByte_eq]; decide

/-- The physical byte past EOF is still in the page. -/
example : (image.root.readRange 11 1).toList = [0xff] := by decide +kernel

/-- Retagging keeps the relation: it depends only on the bytes. -/
example : image.Denotes (tokens.mapTags fun _ => ()) :=
  ⟨image_denotes.1, image_denotes.2.trans (TBytes.bytes_mapTags _ tokens).symm⟩

/-- A one-leaf tree over the same bytes is related too, and is byte-equivalent. -/
def oneLeaf : TBytes Unit 10 := .leaf () 10 0x0a090000000004030201 (by decide)

example : image.Denotes oneLeaf := File.denotes_of_check (w := 4) (by decide)

/-! ## Kernel rejections -/

/-- Same width, one changed byte in token `c`. -/
def tokensChanged : TBytes Tag 10 :=
  .node .file
    (.node .header (.leaf .a 3 0x030201 (by decide)) (.leaf .b 3 0x000004 (by decide)))
    (.leaf .c 4 0x0b090000 (by decide))

/-- Same width, a nonzero byte where the sparse zero page is. -/
def tokensSparse : TBytes Unit 10 := .leaf () 10 0x0a090000010004030201 (by decide)

/-- The physical byte past EOF is not part of the file. -/
def tokensPastEof : TBytes Unit 11 := .leaf () 11 0xff0a090000000004030201 (by decide)

/-- A strict prefix of the file. -/
def tokensShort : TBytes Unit 9 := .leaf () 9 0x090000000004030201 (by decide)

example : File.denotesCheck 4096 image tokensChanged = false ∧
    File.denotesCheck 4096 image tokensSparse = false ∧
    File.denotesCheck 4096 image tokensPastEof = false ∧
    File.denotesCheck 4096 image tokensShort = false ∧
    File.denotesCheck 0 image tokens = false := by decide

/-- The empty file over a nonzero backing page denotes the empty tree. -/
def emptyImage : File 2 := ⟨0, 0, .leaf p2, by decide⟩

example : emptyImage.Denotes (TBytes.empty : TBytes Tag 0) :=
  File.denotes_of_check (w := 4096) (by decide)

end Silmaril.Machine.HDD.Tagged.Tests
