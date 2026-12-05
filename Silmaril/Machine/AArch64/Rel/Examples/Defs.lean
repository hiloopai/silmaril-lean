module

public import Silmaril.Machine.AArch64.Step.Defs
public import Silmaril.Machine.AArch64.Memory.Image.Defs

/-!
# AArch64 written as rules: three small memories for the whole-step examples

Most worked examples of `Silmaril.Machine.AArch64.Rel.Examples.Thms` use the memory of
`Silmaril.Machine.AArch64.Step.Examples.Defs`. That memory cannot show three things: its
only word that does not decode is `00000000`, its last four bytes hold a RET, and those
bytes are mapped. The memories here are one case each.

* `rejectedWordMemory`: one word of code at `0x1000`, `d65f03c1`. It is not zero and
  `decode` gives `none` for it (`decode_d65f03c1` in
  `Silmaril.Machine.AArch64.Decode.Thms`: the RET form with `op4 = 00001`).
* `lastAddsMemory`: the last four bytes of the address space hold `2b010000`,
  `ADDS W0, W0, W1`, an instruction that does not branch.
* `emptyMemory`: no region and no byte.

Each word is stored least significant byte first: `c1 03 5f d6` is `0xd65f03c1`. Each is
an `abbrev` over an image (`Silmaril.Machine.AArch64.Memory.Image.Defs`), so that the
rewriting step of the recipe sees the image and the kernel checks the facts about it.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64.Rel.Examples

open Silmaril.Process (Memory)

/-- Four bytes of code at `0x1000`, readable and executable: the word `d65f03c1`, which is
not zero and does not decode. Nothing is mapped anywhere else. -/
abbrev rejectedWordMemory : Memory :=
  Image.memory
    [{ base := 0x1000, size := 4,
       permissions := { read := true, write := false, execute := true } }]
    [(0x1000, [0xc1, 0x03, 0x5f, 0xd6])]

/-- The last four bytes of the address space, readable and executable: the word `2b010000`,
`ADDS W0, W0, W1`. Nothing is mapped anywhere else. -/
abbrev lastAddsMemory : Memory :=
  Image.memory
    [{ base := 0xFFFFFFFFFFFFFFFC, size := 4,
       permissions := { read := true, write := false, execute := true } }]
    [(0xFFFFFFFFFFFFFFFC, [0x00, 0x00, 0x01, 0x2b])]

/-- No region and no byte: every fetch fails. -/
abbrev emptyMemory : Memory := Image.memory [] []

end Silmaril.Machine.AArch64.Rel.Examples
