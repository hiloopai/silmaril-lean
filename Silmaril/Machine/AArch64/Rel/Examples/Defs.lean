module

public import Silmaril.Machine.AArch64.Step.Defs
public import Silmaril.Machine.AArch64.Step.Examples.Defs
public import Silmaril.Machine.AArch64.Memory.Image.Defs

/-!
# AArch64 written as rules: small memories and register states for the examples

Most worked examples of `Silmaril.Machine.AArch64.Rel.Examples.Thms` use the memory of
`Silmaril.Machine.AArch64.Step.Examples.Defs`. That memory cannot show four things: its
only word that does not decode is `00000000`, its last four bytes hold a RET, those bytes
are mapped, and it holds no B.cond and no ORR. The memories here are one case each.

* `rejectedWordMemory`: one word of code at `0x1000`, `d65f03c1`. It is not zero and
  `decode` gives `none` for it (`decode_d65f03c1` in
  `Silmaril.Machine.AArch64.Decode.Thms`: the RET form with `op4 = 00001`).
* `lastAddsMemory`: the last four bytes of the address space hold `2b010000`,
  `ADDS W0, W0, W1`, an instruction that does not branch.
* `emptyMemory`: no region and no byte.
* `branchMemory`: two words of code, `5400008b` at `0x1004` and `2a0103e0` at `0x1014`.
  They are the B.LT and the `MOV W0, W1` of the fixture `clamp_i32` in
  `tools/aarch64-difftest/fixtures/pinned/words.txt`, at the distance they have there: the
  B.LT branches 16 bytes forward, to the MOV.

Each word is stored least significant byte first: `c1 03 5f d6` is `0xd65f03c1`. Each is
an `abbrev` over an image (`Silmaril.Machine.AArch64.Memory.Image.Defs`), so that the
rewriting step of the recipe sees the image and the kernel checks the facts about it.

The register states for the examples of B.cond and ORR, each written out by hand:

* `branch0 flags`: the state before a B.cond at `0x1004`, with the given flags.
* `orr0`: the state before an ORR at `0x1014`, with two operands that differ in every
  hex digit of the upper half.
* `orrShift0`: the state before an ORR with a shifted operand, at `0x1014`.

The examples of LDRB, CBZ, CBNZ, MOVZ and NOP need nothing from this module: they use the
states `loadCore sp pc` and the memories `loadMemory`, `stackMemory`, `lastLdrbMemory`,
`lastLdrbSpMemory` and `lastCbzMemory` of `Silmaril.Machine.AArch64.Step.Examples.Defs`,
for one instruction and for a whole step alike. The examples of BRK, ADD (immediate), LDR
and STR use `loadCore sp pc` and the memory `storeMemory` of that module.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64.Rel.Examples

open Silmaril.Process (Memory)
open Silmaril.Machine.AArch64.Step.Examples (zero core0)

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

/-- Two words of code, each readable and executable: `5400008b` at `0x1004`, `B.LT` to the
address 16 bytes on, and `2a0103e0` at `0x1014`, `MOV W0, W1`, which is that address.
Nothing is mapped anywhere else: not `0x1008`, the address after the branch, either. -/
abbrev branchMemory : Memory :=
  Image.memory
    [{ base := 0x1004, size := 4,
       permissions := { read := true, write := false, execute := true } },
     { base := 0x1014, size := 4,
       permissions := { read := true, write := false, execute := true } }]
    [(0x1004, [0x8b, 0x00, 0x00, 0x54]), (0x1014, [0xe0, 0x03, 0x01, 0x2a])]

/-! ## Register states for B.cond and ORR -/

/-- Before a B.cond at `0x1004`: X0 = `0xDEADBEEF_FFFFFFFF`, X1 = 1, X30 = `0x4000` (as in
`core0`), SP = `0x8000`, the flags `flags`, PC = `0x1004`.

X0, X1, X30 and the stack pointer are not zero, and the flags are a parameter, so that an
example can show that a branch reads the flags and writes nothing but the PC. -/
def branch0 (flags : NZCV) : State :=
  ((core0.writeSP .w64 0x8000#64).setNZCV flags).setPC 0x1004#64

/-- Before an ORR at `0x1014`: X0 = `0xDEADBEEF_FFFFFFFF`, X1 = `0xF0F0F0F0_00FF00FF`,
X2 = `0x0F0F0F0F_0000FFFF`, X3 = `0xAAAAAAAA_55555555`, SP = `0x8000`, the flags N=1 Z=0
C=1 V=1, PC = `0x1014`.

X1 and X2 are chosen so that OR, AND and exclusive OR of them all differ: in the upper half
no bit is set in both, in the lower half `0x000000FF` is set in both, `0x00FFFF00` in one
of them, and `0xFF000000` in neither. X0 and X3 are destinations whose old values are not
zero in either half. The stack pointer is not zero, so that register 31 as an operand can
be told from it. The flags are not all zero, so that a write of the flags would show. -/
def orr0 : State :=
  ((((((zero.writeX .w64 0 0xDEADBEEFFFFFFFFF#64).writeX .w64 1 0xF0F0F0F000FF00FF#64).writeX
    .w64 2 0x0F0F0F0F0000FFFF#64).writeX .w64 3 0xAAAAAAAA55555555#64).writeSP .w64
    0x8000#64).setNZCV ⟨true, false, true, true⟩).setPC 0x1014#64

/-- Before an ORR with a shifted operand, at `0x1014`: X1 = `0x00000000_00000100`,
X2 = `0xC0000000_80000005`, all else zero.

X2 has bits 63, 62, 31, 2 and 0 set: bits at both ends of both halves, so that a shift to
the left, a shift to the right, a rotation, and a shift at 32 bits in the place of 64 each
give a different value. X1 has the one bit 8, which none of the shifted values has, so that
the OR shows both operands. -/
def orrShift0 : State :=
  ((zero.writeX .w64 1 0x100#64).writeX .w64 2 0xC000000080000005#64).setPC 0x1014#64

end Silmaril.Machine.AArch64.Rel.Examples
