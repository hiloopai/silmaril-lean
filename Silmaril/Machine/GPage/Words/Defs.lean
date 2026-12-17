module

public import Silmaril.Machine.GPage.Defs

/-! # Word-width specialisations of `GPage`

Convenience abbreviations for common fixed-width element types.
Heights index **elements** (each slot holds one word), not bytes.

| Abbrev | Element | Bytes/slot |
|--------|---------|-----------|
| `GPage16 h` | `UInt16` | 2 |
| `GPage32 h` | `UInt32` | 4 |
| `GPage64 h` | `UInt64` | 8 |

All theorems from `Silmaril.Machine.GPage.Thms` apply without modification:
just unfold the abbreviation. No new axioms or theorems are needed.

## ASCII follow-up

`Silmaril.Formats.Ascii.Checked` landed at e9874c965d (#6726). The
ASCII specialisation uses `Silmaril.Formats.Ascii.Checked.Char` — a
`structure` wrapping a `_root_.Char` with a code-point-below-0x80 proof,
carrying `DecidableEq` and `Inhabited`.

A thin adapter `Silmaril.Machine.GPage.Ascii.Defs` (a follow-up to this
PR) will provide `abbrev GPageAscii (h : Nat) := GPage Checked.Char h`
and checked examples. That module imports `Silmaril.Formats.Ascii.Checked.Defs`
directly; the `Machine → Formats` edge is already declared in `regions.toml`.
The generic foundations (`GPage`, normalize, word aliases) carry no Formats
import — only the thin optional adapter does.
-/

@[expose] public section

namespace Silmaril.Machine.GPage

/-! ## Abbreviations -/

/-- Height-`h` page of `UInt16` values (2 bytes per slot). -/
abbrev GPage16 (h : Nat) : Type := GPage UInt16 h

/-- Height-`h` page of `UInt32` values (4 bytes per slot). -/
abbrev GPage32 (h : Nat) : Type := GPage UInt32 h

/-- Height-`h` page of `UInt64` values (8 bytes per slot). -/
abbrev GPage64 (h : Nat) : Type := GPage UInt64 h

/-! ## Checked examples (kernel-verified with `decide +kernel` or `rfl`) -/

section WordExamples

/-! ### UInt16 -/

/-- A height-4 `UInt16` page (16 slots) uniform at 0 reads 0 everywhere. -/
example : (GPage.uniform (0 : UInt16) : GPage16 4).readFin ⟨0, by norm_num⟩ = 0 := rfl

/-- After writing `0xABCD` to slot 5, that slot reads back correctly. -/
example :
    ((GPage.uniform (0 : UInt16) : GPage16 4).updateFin ⟨5, by norm_num⟩ 0xABCD).readFin
      ⟨5, by norm_num⟩ = 0xABCD := by decide +kernel

/-- Other slots are unchanged after the write. -/
example :
    ((GPage.uniform (0 : UInt16) : GPage16 4).updateFin ⟨5, by norm_num⟩ 0xABCD).readFin
      ⟨2, by norm_num⟩ = 0 := by decide +kernel

/-- A height-10 `UInt16` page (1024 slots) uniform at `0xFFFF` costs O(1) space. -/
example : (GPage.uniform (0xFFFF : UInt16) : GPage16 10).nodeCount = 1 := rfl

/-- Mapping `· + 1` over a uniform `UInt16` page preserves the uniform structure. -/
example :
    GPage.map (· + 1) (GPage.uniform (0 : UInt16) : GPage16 4) =
    GPage.uniform 1 := rfl

/-! ### UInt32 -/

/-- A height-4 `UInt32` page uniform at `0xDEADBEEF` reads that value everywhere. -/
example :
    (GPage.uniform (0xDEADBEEF : UInt32) : GPage32 4).readFin ⟨15, by norm_num⟩
    = 0xDEADBEEF := rfl

/-- After writing `0` to slot 15, that slot reads back zero. -/
example :
    ((GPage.uniform (0xDEADBEEF : UInt32) : GPage32 4).updateFin ⟨15, by norm_num⟩ 0).readFin
      ⟨15, by norm_num⟩ = 0 := by decide +kernel

/-- Slot 0 is unchanged by the write to slot 15. -/
example :
    ((GPage.uniform (0xDEADBEEF : UInt32) : GPage32 4).updateFin ⟨15, by norm_num⟩ 0).readFin
      ⟨0, by norm_num⟩ = 0xDEADBEEF := by decide +kernel

/-- A large uniform `UInt32` page (height 16, 65536 slots) has 1 node. -/
example : (GPage.uniform (42 : UInt32) : GPage32 16).nodeCount = 1 := rfl

/-- Int-indexed safe read on a `UInt32` page: in-range index returns `some`. -/
example :
    (GPage.uniform (7 : UInt32) : GPage32 4).get? 3 = some 7 := by decide +kernel

/-- Int-indexed safe read: negative index returns `none`. -/
example : (GPage.uniform (7 : UInt32) : GPage32 4).get? (-1) = none := by decide +kernel

/-- Int-indexed safe read: overflow index returns `none`. -/
example : (GPage.uniform (7 : UInt32) : GPage32 4).get? 16 = none := by decide +kernel

/-! ### UInt64 -/

/-- A height-4 `UInt64` page uniform at `0xCAFEBABE` reads that value. -/
example :
    (GPage.uniform (0xCAFEBABE : UInt64) : GPage64 4).readFin ⟨3, by norm_num⟩
    = 0xCAFEBABE := rfl

/-- After writing `1` to slot 0, slot 0 reads back 1. -/
example :
    ((GPage.uniform (0 : UInt64) : GPage64 4).updateFin ⟨0, by norm_num⟩ 1).readFin
      ⟨0, by norm_num⟩ = 1 := by decide +kernel

/-- Slot 1 is unchanged by the write to slot 0. -/
example :
    ((GPage.uniform (0 : UInt64) : GPage64 4).updateFin ⟨0, by norm_num⟩ 1).readFin
      ⟨1, by norm_num⟩ = 0 := by decide +kernel

/-- A height-20 `UInt64` page (1 048 576 slots) stays at 1 node when uniform. -/
example : (GPage.uniform (0 : UInt64) : GPage64 20).nodeCount = 1 := rfl

/-- Nested pages: a height-2 page of `UInt32` pages is itself a `GPage`. -/
example :
    (GPage.uniform (GPage.uniform (0 : UInt32) : GPage32 4) : GPage (GPage32 4) 2).nodeCount
    = 1 := rfl

end WordExamples

end Silmaril.Machine.GPage
