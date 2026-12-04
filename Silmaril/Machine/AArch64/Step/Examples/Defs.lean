module

public import Silmaril.Machine.AArch64.Step.Defs
public import Silmaril.Machine.AArch64.Memory.Image.Defs

/-!
# AArch64 step: example machine states

The memory and the register states of the worked examples in
`Silmaril.Machine.AArch64.Step.Examples.Thms`. The memory is given by its regions and by an
image (`Silmaril.Machine.AArch64.Memory.Image.Defs`), so that the facts about it are checked
by the kernel.

* `memory`: five regions. Code at `0x1000` (read and execute) holds the three instructions
  of a saturating 32-bit addition and one word that does not decode. Data at `0x2000` (read
  and write, no execute), one execute-only word at `0x3000`, and the last four bytes of the
  address space each hold a RET. More code at `0x5000` holds a compare, a select, a
  subtraction and an addition with a shifted operand. Every byte of a region has a value.
  The image also has a RET at `0x9000`, where no region is.
* `zero`, `core0`, `core1`, `core2`: the register state before the first instruction of the
  addition and after the first and the second, each written out by hand.
* `second0` to `second4`: the same for the four instructions at `0x5000`.

The three code words are those of the fixture `sat_add_u32` in
`tools/aarch64-difftest/fixtures/pinned/words.txt`: `2b010000` (`ADDS W0, W0, W1`),
`5a9f3000` (`CSINV W0, W0, WZR, CC`), `d65f03c0` (`RET`).

`memory` is an `abbrev`, so that the rewriting step of the recipe sees the image.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64.Step.Examples

open Silmaril.Process (Memory Region)

/-! ## The example memory -/

/-- Code (read + execute), data (read + write), an execute-only word, more code, the last
word.

* `0x1000`, 16 bytes: readable and executable.
* `0x2000`, 4 bytes: readable and writable, not executable.
* `0x3000`, 4 bytes: executable only.
* `0x5000`, 16 bytes: readable and executable.
* `0xFFFFFFFFFFFFFFFC`, 4 bytes: readable and executable; the last aligned word of the
  address space (`lastInstrAddress`).

Nothing is mapped anywhere else. -/
def regions : List Region :=
  [ { base := 0x1000, size := 16,
      permissions := { read := true, write := false, execute := true } },
    { base := 0x2000, size := 4,
      permissions := { read := true, write := true, execute := false } },
    { base := 0x3000, size := 4,
      permissions := { read := false, write := false, execute := true } },
    { base := 0x5000, size := 16,
      permissions := { read := true, write := false, execute := true } },
    { base := 0xFFFFFFFFFFFFFFFC, size := 4,
      permissions := { read := true, write := false, execute := true } } ]

/-- `0x1000`: ADDS W0, W0, W1 (`2b010000`); CSINV W0, W0, WZR, CC (`5a9f3000`); RET
(`d65f03c0`); the word `00000000`. `0x2000`, `0x3000`, `0x9000` and the last word: RET.
`0x5000`: CMP W0, W1 (`6b01001f`); CSEL W0, W0, W2, LE (`1a82d000`); SUB X0, X1, X0
(`cb000020`); ADD X0, X1, X2, LSL #3 (`8b020c20`).

Each word is stored least significant byte first: `00 00 01 2b` is `0x2b010000`. The word
`00000000` at `0x100C` is not decoded by the model. The RET at `0x9000` has a value and no
region: it is there so that a fetch at `0x9000` fails for the missing region alone. -/
def image : Image :=
  [ (0x1000, [0x00, 0x00, 0x01, 0x2b,  0x00, 0x30, 0x9f, 0x5a,
              0xc0, 0x03, 0x5f, 0xd6,  0x00, 0x00, 0x00, 0x00]),
    (0x2000, [0xc0, 0x03, 0x5f, 0xd6]),
    (0x3000, [0xc0, 0x03, 0x5f, 0xd6]),
    (0x5000, [0x1f, 0x00, 0x01, 0x6b,  0x00, 0xd0, 0x82, 0x1a,
              0x20, 0x00, 0x00, 0xcb,  0x20, 0x0c, 0x02, 0x8b]),
    (0x9000, [0xc0, 0x03, 0x5f, 0xd6]),
    (0xFFFFFFFFFFFFFFFC, [0xc0, 0x03, 0x5f, 0xd6]) ]

/-- The example memory. It is an `abbrev`, so that the rewriting step sees the image. -/
abbrev memory : Memory := Image.memory regions image

/-! ## Register states -/

/-- All registers, SP, PC and flags zero. -/
def zero : State :=
  { regs := fun _ => 0, sp := 0, pc := 0, nzcv := ⟨false, false, false, false⟩ }

/-- X0 = `0xDEADBEEF_FFFFFFFF` (so W0 = `0xFFFFFFFF`), X1 = 1, X30 = `0x4000`, PC = `0x1000`.

The upper half of X0 is not zero, so that the 32-bit write of the first instruction can be
seen to clear it. X30 is the return address. -/
def core0 : State :=
  (((zero.writeX .w64 0 0xDEADBEEFFFFFFFFF#64).writeX .w64 1 0x1#64).writeX .w64 30
    0x4000#64).setPC 0x1000#64

/-- After ADDS W0, W0, W1: W0 = 0, flags N=0 Z=1 C=1 V=0, PC = `0x1004`.

`0xFFFFFFFF + 1` is `0x1_00000000`: the 32-bit result is 0 (Z = 1, N = 0) with a carry out
(C = 1). As signed numbers it is `-1 + 1 = 0`, which does not overflow (V = 0). -/
def core1 : State :=
  ((core0.writeX .w32 0 0x0#32).setNZCV ⟨false, true, true, false⟩).setPC 0x1004#64

/-- After CSINV W0, W0, WZR, CC with C = 1: W0 = `0xFFFFFFFF`, PC = `0x1008`.

CC holds when C = 0. Here C = 1, so the else branch is taken: W0 = NOT WZR, all ones. This
is the saturated sum. -/
def core2 : State := (core1.writeX .w32 0 0xFFFFFFFF#32).setPC 0x1008#64

/-! ## Register states of the second run -/

/-- As `core0` with X2 = 5 and PC = `0x5000`: X0 = `0xDEADBEEF_FFFFFFFF`, X1 = 1, flags all
zero. -/
def second0 : State := (core0.writeX .w64 2 0x5#64).setPC 0x5000#64

/-- After CMP W0, W1, that is SUBS WZR, W0, W1: flags N=1 Z=0 C=1 V=0, PC = `0x5004`. No
register changes: the destination is the zero register.

`0xFFFFFFFF - 1` is `0xFFFFFFFE`: negative as a signed number (N = 1), not zero (Z = 0).
There is no borrow, since 1 ≤ `0xFFFFFFFF` as unsigned numbers (C = 1). As signed numbers
it is `-1 - 1 = -2`, which does not overflow (V = 0). -/
def second1 : State := (second0.setNZCV ⟨true, false, true, false⟩).setPC 0x5004#64

/-- After CSEL W0, W0, W2, LE with N=1 Z=0 V=0: W0 keeps `0xFFFFFFFF` and bits 63:32 of X0
are cleared, PC = `0x5008`.

LE holds when Z = 1 or N ≠ V. Here N ≠ V, so the condition holds and W0 is written with
W0, not with W2 = 5. The 32-bit write clears the upper half of X0, which held
`0xDEADBEEF`. -/
def second2 : State := (second1.writeX .w32 0 0xFFFFFFFF#32).setPC 0x5008#64

/-- After SUB X0, X1, X0: X0 = `1 - 0xFFFFFFFF` modulo `2^64` = `0xFFFFFFFF_00000002`, PC =
`0x500C`. The flags stay. -/
def second3 : State := (second2.writeX .w64 0 0xFFFFFFFF00000002#64).setPC 0x500C#64

/-- After ADD X0, X1, X2, LSL #3: X0 = `1 + 5 * 8` = 41 = `0x29`, PC = `0x5010`. The flags
stay. -/
def second4 : State := (second3.writeX .w64 0 0x29#64).setPC 0x5010#64

end Silmaril.Machine.AArch64.Step.Examples
