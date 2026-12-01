module

public import Silmaril.Machine.GPage.Defs
import Silmaril.Formats.Ascii.Checked.Defs

/-! # ASCII-character page specialisation (`Silmaril.Machine.GPage.Ascii`)

`GPageAscii h` is a height-`h` compressed page of checked ASCII characters,
using `Silmaril.Formats.Ascii.Checked.Char` as the value type.

## Value type

`Silmaril.Formats.Ascii.Checked.Char` (from #6726) is a `structure` wrapping
a `_root_.Char` with a proof that its code point is below `0x80`. It carries
`DecidableEq`, `Inhabited`, and a `BEq` derived from `DecidableEq`. Every
theorem from `Silmaril.Machine.GPage.Thms` applies by unfolding `GPageAscii`.

## Import discipline

This module is the **only** module in the `Machine.GPage` family that imports
`Silmaril.Formats.Ascii.Checked.Defs`. The generic foundations (`GPage.Defs`,
`GPage.Thms`, `GPage.Words.Defs`, `GPage.Normalize.Defs`) carry no `Formats`
import. The `Machine → Formats` edge is already declared in `regions.toml`, so
this thin adapter introduces no new dependency edge.

## Examples

All examples use `decide +kernel` (kernel-checked) or `rfl` (definitional).
-/

@[expose] public section

namespace Silmaril.Machine.GPage

open Silmaril.Formats.Ascii.Checked

/-! ## Abbreviation -/

/-- Height-`h` page of checked ASCII characters.
Every slot holds a `Silmaril.Formats.Ascii.Checked.Char`; the uniform
default is `⟨'\x00', …⟩` (the null character, code point 0x00). -/
abbrev GPageAscii (h : Nat) : Type := GPage Char h

/-! ## Checked examples (kernel-verified) -/

section AsciiExamples

/-- A height-4 `GPageAscii` uniform at the null character has 1 node. -/
example : (GPage.uniform (default : Char) : GPageAscii 4).nodeCount = 1 := rfl

/-- A uniform null page reads the null character at every slot. -/
example :
    (GPage.uniform (default : Char) : GPageAscii 4).readFin ⟨0, by norm_num⟩ =
    default := rfl

/-- Write a checked ASCII character to slot 3 and read it back. -/
example :
    let c : Char := ⟨'A', by decide⟩
    ((GPage.uniform (default : Char) : GPageAscii 4).updateFin ⟨3, by norm_num⟩ c).readFin
      ⟨3, by norm_num⟩ = ⟨'A', by decide⟩ := by decide +kernel

/-- Other slots are unchanged after the write. -/
example :
    let c : Char := ⟨'A', by decide⟩
    ((GPage.uniform (default : Char) : GPageAscii 4).updateFin ⟨3, by norm_num⟩ c).readFin
      ⟨2, by norm_num⟩ = default := by decide +kernel

/-- A uniform null page has uniform structure: `map` preserves the uniform. -/
example :
    GPage.map (fun _ => (⟨'z', by decide⟩ : Char))
      (GPage.uniform (default : Char) : GPageAscii 4) =
    GPage.uniform ⟨'z', by decide⟩ := rfl

/-- `nodeCount_map`: map preserves the structural node count. -/
example :
    (GPage.map (fun _ => (⟨'z', by decide⟩ : Char))
      (GPage.uniform (default : Char) : GPageAscii 4)).nodeCount =
    (GPage.uniform (default : Char) : GPageAscii 4).nodeCount := rfl

/-- A tall ASCII page (height 10, 1024 slots) uniform at space is O(1). -/
example : (GPage.uniform (⟨' ', by decide⟩ : Char) : GPageAscii 10).nodeCount = 1 := rfl

/-- Int-indexed safe read: in-range index on a uniform page returns `some`. -/
example :
    (GPage.uniform (⟨'A', by decide⟩ : Char) : GPageAscii 4).get? 7 =
    some ⟨'A', by decide⟩ := by decide +kernel

/-- Int-indexed safe read: negative index returns `none`. -/
example :
    (GPage.uniform (⟨'A', by decide⟩ : Char) : GPageAscii 4).get? (-1) = none := by
  decide +kernel

/-- Int-indexed safe read: overflow index returns `none`. -/
example :
    (GPage.uniform (⟨'A', by decide⟩ : Char) : GPageAscii 4).get? 16 = none := by
  decide +kernel

end AsciiExamples

end Silmaril.Machine.GPage
