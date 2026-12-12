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
* `loadMemory`: a second memory, of six regions, for the examples of LDRB, CBZ, CBNZ, MOVZ
  and NOP. Code at `0x1000` holds thirteen words. Four data regions hold bytes chosen so
  that a wrong address, a wrong extension or a wrong offset loads a different byte, one of
  them may be written and not read, and the last holds a stack around `0x8000`.
* `loadCore sp pc`: the register state those examples start from, with a different value
  in every register and the stack pointer and the PC as given.
* `stackMemory`: a third memory, of three regions: three words of code, among them the two
  loads from the stack pointer that `loadMemory` does not hold, four bytes that may be
  executed and not read, and the same stack as `loadMemory`.
* `lastLdrbMemory`, `lastLdrbSpMemory`, `lastCbzMemory`, `lastBrkMemory`: four memories of
  one word each, at the last instruction address: a load, a load from the stack pointer, a
  CBZ and a BRK. `nearLastBrkMemory`: the same BRK word one instruction before the last
  instruction address.
* `storeMemory`: a fourth memory, of seven regions, for the examples of BRK, ADD
  (immediate), LDR and STR. Code at `0x1000` holds sixteen words: a BRK, three ADD
  (immediate), and twelve words of LDR and STR (immediate). The data regions differ in
  their permissions: one may be read and written, one only read, one only executed, one
  only written; then a stack around `0x7ff0`, and the last eight bytes of the address
  space, where a load or a store of eight bytes at the last four would pass `2^64`. The
  examples on it start from `loadCore sp pc`. A store does not change this definition: the
  memory after a store is written in the examples as the same regions with the stored
  bytes in front of the image.

The three code words are those of the fixture `sat_add_u32` in
`tools/aarch64-difftest/fixtures/pinned/words.txt`: `2b010000` (`ADDS W0, W0, W1`),
`5a9f3000` (`CSINV W0, W0, WZR, CC`), `d65f03c0` (`RET`).

The memories are `abbrev`s, so that the rewriting step of the recipe sees the image.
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

/-! ## A second memory: loads, compare and branch, MOVZ, NOP -/

/-- Code, four data regions and a stack.

* `0x1000`, 52 bytes: readable and executable; thirteen words of code.
* `0x1800`, 16 bytes: readable only. It lies `0x800` below `0x2000`.
* `0x2000`, 16 bytes: readable and writable; the data most loads read.
* `0x2800`, 16 bytes: readable and writable. It lies `0x800` above `0x2000`.
* `0x3000`, 16 bytes: writable only. A load from it fails.
* `0x7ff0`, 32 bytes: readable and writable; a stack, with `0x8000` in the middle.

Nothing is mapped anywhere else: not at `0x4000`, `0x2010`, `0x8800`, `0x87f8`, `0x2203`
or address 0, which the examples use as addresses where a load fails. -/
def loadRegions : List Region :=
  [ { base := 0x1000, size := 52,
      permissions := { read := true, write := false, execute := true } },
    { base := 0x1800, size := 16,
      permissions := { read := true, write := false, execute := false } },
    { base := 0x2000, size := 16,
      permissions := { read := true, write := true, execute := false } },
    { base := 0x2800, size := 16,
      permissions := { read := true, write := true, execute := false } },
    { base := 0x3000, size := 16,
      permissions := { read := false, write := true, execute := false } },
    { base := 0x7ff0, size := 32,
      permissions := { read := true, write := true, execute := false } } ]

/-- The bytes of `loadMemory`.

Code, each word least significant byte first:

* `0x1000`: `39400001`, `LDRB W1, [X0]`.
* `0x1004`: `38401c22`, `LDRB W2, [X1, #1]!`.
* `0x1008`: `38401422`, `LDRB W2, [X1], #1`.
* `0x100c`: `394003e0`, `LDRB W0, [SP]`.
* `0x1010`: `384017e0`, `LDRB W0, [SP], #1`.
* `0x1014`: `396003e0`, `LDRB W0, [SP, #2048]`.
* `0x1018`: `3940001f`, `LDRB WZR, [X0]`.
* `0x101c`: `340000c1`, `CBZ W1` to the address 24 bytes on.
* `0x1020`: `35ffffe2`, `CBNZ W2` to the address 4 bytes back.
* `0x1024`: `52b00021`, `MOVZ W1, #0x8001, LSL #16`.
* `0x1028`: `d503201f`, `NOP`.
* `0x102c`: `d503241f`, a hint word that the model does not decode (BTI).
* `0x1030`: `38401c21`, `LDRB W1, [X1, #1]!`, which the model does not decode (writeback
  with the base register as the target).

Data:

* `0x1800`: `5a`, then fifteen bytes `00`.
* `0x2000`: `68 ff 00 80 01 02 03 04 05 06 07 08 09 0a 0b 0c`. The byte at `0x2001` is
  `ff` and the byte at `0x2003` is `80`: both have their top bit set, so a sign extension
  would show. The byte at `0x200f` is the last of the region.
* `0x2800`: `a7`, then fifteen bytes `00`.
* `0x3000`: sixteen bytes `11`, which have a value and may not be read.
* `0x7ff0`: `f0 f1 f2 f3 f4 f5 f6 f7 c3 f9 fa fb fc fd fe ff`, then from `0x8000`
  `3c 99 02 03 04 05 06 07 08 09 0a 0b 0c 0d 0e 0f`. So the byte at `0x7ff8` is `c3`, at
  `0x8000` `3c`, at `0x8001` `99` and at `0x8005` `05`. -/
def loadImage : Image :=
  [ (0x1000, [0x01, 0x00, 0x40, 0x39,  0x22, 0x1c, 0x40, 0x38,
              0x22, 0x14, 0x40, 0x38,  0xe0, 0x03, 0x40, 0x39,
              0xe0, 0x17, 0x40, 0x38,  0xe0, 0x03, 0x60, 0x39,
              0x1f, 0x00, 0x40, 0x39,  0xc1, 0x00, 0x00, 0x34,
              0xe2, 0xff, 0xff, 0x35,  0x21, 0x00, 0xb0, 0x52,
              0x1f, 0x20, 0x03, 0xd5,  0x1f, 0x24, 0x03, 0xd5,
              0x21, 0x1c, 0x40, 0x38]),
    (0x1800, [0x5a, 0x00, 0x00, 0x00,  0x00, 0x00, 0x00, 0x00,
              0x00, 0x00, 0x00, 0x00,  0x00, 0x00, 0x00, 0x00]),
    (0x2000, [0x68, 0xff, 0x00, 0x80,  0x01, 0x02, 0x03, 0x04,
              0x05, 0x06, 0x07, 0x08,  0x09, 0x0a, 0x0b, 0x0c]),
    (0x2800, [0xa7, 0x00, 0x00, 0x00,  0x00, 0x00, 0x00, 0x00,
              0x00, 0x00, 0x00, 0x00,  0x00, 0x00, 0x00, 0x00]),
    (0x3000, [0x11, 0x11, 0x11, 0x11,  0x11, 0x11, 0x11, 0x11,
              0x11, 0x11, 0x11, 0x11,  0x11, 0x11, 0x11, 0x11]),
    (0x7ff0, [0xf0, 0xf1, 0xf2, 0xf3,  0xf4, 0xf5, 0xf6, 0xf7,
              0xc3, 0xf9, 0xfa, 0xfb,  0xfc, 0xfd, 0xfe, 0xff,
              0x3c, 0x99, 0x02, 0x03,  0x04, 0x05, 0x06, 0x07,
              0x08, 0x09, 0x0a, 0x0b,  0x0c, 0x0d, 0x0e, 0x0f]) ]

/-- The second example memory. It is an `abbrev`, so that the rewriting step sees the
image. -/
abbrev loadMemory : Memory := Image.memory loadRegions loadImage

/-- The register state the examples on `loadMemory` start from: register Xi holds
`0xA5A5A5A5_A5A5A500 + i` for i from 0 to 30, the stack pointer is `sp`, the PC is `pc`,
and the flags are N=1 Z=0 C=1 V=0.

Every register holds a different value with all of its upper bits set, so that a write to
the wrong register, or a write that keeps upper bits, shows. No register is zero, so that
register 31 read as the zero register can be told from a register. The flags are not all
zero, so that a write of the flags would show. An example writes the registers it needs
first, with 64-bit writes. -/
def loadCore (sp pc : BitVec 64) : State :=
  { regs := fun i => 0xA5A5A5A5A5A5A500#64 + BitVec.ofNat 64 i.val, sp := sp, pc := pc,
    nzcv := ⟨true, false, true, false⟩ }

/-! ## A third memory: loads from the stack pointer, and bytes that may not be read -/

/-- Code, an execute-only word and a stack.

* `0x1000`, 12 bytes: readable and executable; three words of code.
* `0x3000`, 4 bytes: executable only. A fetch from it succeeds and a load from it fails.
* `0x7ff0`, 32 bytes: readable and writable; the stack of `loadMemory`, with the same
  bytes.

Nothing is mapped anywhere else. -/
def stackRegions : List Region :=
  [ { base := 0x1000, size := 12,
      permissions := { read := true, write := false, execute := true } },
    { base := 0x3000, size := 4,
      permissions := { read := false, write := false, execute := true } },
    { base := 0x7ff0, size := 32,
      permissions := { read := true, write := true, execute := false } } ]

/-- The bytes of `stackMemory`.

Code, each word least significant byte first:

* `0x1000`: `38410fe0`, `LDRB W0, [SP, #16]!`.
* `0x1004`: `394017e0`, `LDRB W0, [SP, #5]`.
* `0x1008`: `39400001`, `LDRB W1, [X0]`.

`0x3000`: `c0 03 5f d6`, the word `d65f03c0` (RET), in the region that may be executed and
not read.

`0x7ff0`: the 32 bytes of the stack of `loadMemory`. So the byte at `0x7ff0` is `f0`, at
`0x8000` `3c`, at `0x8005` `05` and at `0x8008` `08`. -/
def stackImage : Image :=
  [ (0x1000, [0xe0, 0x0f, 0x41, 0x38,  0xe0, 0x17, 0x40, 0x39,
              0x01, 0x00, 0x40, 0x39]),
    (0x3000, [0xc0, 0x03, 0x5f, 0xd6]),
    (0x7ff0, [0xf0, 0xf1, 0xf2, 0xf3,  0xf4, 0xf5, 0xf6, 0xf7,
              0xc3, 0xf9, 0xfa, 0xfb,  0xfc, 0xfd, 0xfe, 0xff,
              0x3c, 0x99, 0x02, 0x03,  0x04, 0x05, 0x06, 0x07,
              0x08, 0x09, 0x0a, 0x0b,  0x0c, 0x0d, 0x0e, 0x0f]) ]

/-- The third example memory. It is an `abbrev`, so that the rewriting step sees the
image. -/
abbrev stackMemory : Memory := Image.memory stackRegions stackImage

/-! ## A fourth memory: BRK, ADD (immediate), LDR and STR, and regions with one permission
each -/

/-- Code, data that may be read and written, data that may only be read, bytes that may
only be executed, bytes that may only be written, a stack, and the last eight bytes of the
address space.

* `0x1000`, 64 bytes: readable and executable; sixteen words of code.
* `0x2000`, 16 bytes: readable and writable.
* `0x2800`, 16 bytes: readable only. A store to it fails.
* `0x3000`, 8 bytes: executable only. A load from it and a store to it fail.
* `0x3800`, 16 bytes: writable only. A load from it fails; a store to it succeeds.
* `0x7fe0`, 32 bytes: readable and writable; a stack, with `0x7ff0` in the middle.
* `0xFFFFFFFFFFFFFFF8`, 8 bytes: readable and writable; the region ends at `2^64`.

Nothing is mapped anywhere else: not at `0x4000`, `0x2010`, `0x7fd0` or `0x8000`. -/
def storeRegions : List Region :=
  [ { base := 0x1000, size := 64,
      permissions := { read := true, write := false, execute := true } },
    { base := 0x2000, size := 16,
      permissions := { read := true, write := true, execute := false } },
    { base := 0x2800, size := 16,
      permissions := { read := true, write := false, execute := false } },
    { base := 0x3000, size := 8,
      permissions := { read := false, write := false, execute := true } },
    { base := 0x3800, size := 16,
      permissions := { read := false, write := true, execute := false } },
    { base := 0x7fe0, size := 32,
      permissions := { read := true, write := true, execute := false } },
    { base := 0xFFFFFFFFFFFFFFF8, size := 8,
      permissions := { read := true, write := true, execute := false } } ]

/-- The bytes of `storeMemory`.

Code, each word least significant byte first (the words are those of the GNU assembler
2.44 for the instructions named):

* `0x1000`: `d4207d00`, `BRK #1000`.
* `0x1004`: `910043e0`, `ADD X0, SP, #16`.
* `0x1008`: `910043ff`, `ADD SP, SP, #16`.
* `0x100c`: `f9400001`, `LDR X1, [X0]`.
* `0x1010`: `b9400001`, `LDR W1, [X0]`.
* `0x1014`: `f940001f`, `LDR XZR, [X0]`.
* `0x1018`: `f9000001`, `STR X1, [X0]`.
* `0x101c`: `b9000001`, `STR W1, [X0]`.
* `0x1020`: `f900001f`, `STR XZR, [X0]`.
* `0x1024`: `f81f0ffe`, `STR X30, [SP, #-16]!`.
* `0x1028`: `f84107fe`, `LDR X30, [SP], #16`.
* `0x102c`: `f8408401`, `LDR X1, [X0], #8`.
* `0x1030`: `f9400401`, `LDR X1, [X0, #8]`.
* `0x1034`: `b9400801`, `LDR W1, [X0, #8]`.
* `0x1038`: `f90007e1`, `STR X1, [SP, #8]`.
* `0x103c`: `11000420`, `ADD W0, W1, #1`.

Data, lowest address first:

* `0x2000`: `11 22 33 44 55 66 77 88 99 aa bb cc dd ee ff 00`. Every byte differs, so that
  a wrong address, a wrong byte count or a wrong byte order gives another value.
* `0x2800`: `a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8`.
* `0x3000`: `c0 03 5f d6` twice, the word `d65f03c0` (RET).
* `0x3800`: sixteen bytes `ee`.
* `0x7fe0`: `e0 e1 … ef`, then from `0x7ff0` on `f0 f1 … ff`: the byte at `0x7fe0 + i` is
  `e0 + i`.
* `0xFFFFFFFFFFFFFFF8`: `01 02 03 04 05 06 07 08`. -/
def storeImage : Image :=
  [ (0x1000, [0x00, 0x7d, 0x20, 0xd4,  0xe0, 0x43, 0x00, 0x91,
              0xff, 0x43, 0x00, 0x91,  0x01, 0x00, 0x40, 0xf9,
              0x01, 0x00, 0x40, 0xb9,  0x1f, 0x00, 0x40, 0xf9,
              0x01, 0x00, 0x00, 0xf9,  0x01, 0x00, 0x00, 0xb9,
              0x1f, 0x00, 0x00, 0xf9,  0xfe, 0x0f, 0x1f, 0xf8,
              0xfe, 0x07, 0x41, 0xf8,  0x01, 0x84, 0x40, 0xf8,
              0x01, 0x04, 0x40, 0xf9,  0x01, 0x08, 0x40, 0xb9,
              0xe1, 0x07, 0x00, 0xf9,  0x20, 0x04, 0x00, 0x11]),
    (0x2000, [0x11, 0x22, 0x33, 0x44,  0x55, 0x66, 0x77, 0x88,
              0x99, 0xaa, 0xbb, 0xcc,  0xdd, 0xee, 0xff, 0x00]),
    (0x2800, [0xa1, 0xa2, 0xa3, 0xa4,  0xa5, 0xa6, 0xa7, 0xa8,
              0xb1, 0xb2, 0xb3, 0xb4,  0xb5, 0xb6, 0xb7, 0xb8]),
    (0x3000, [0xc0, 0x03, 0x5f, 0xd6,  0xc0, 0x03, 0x5f, 0xd6]),
    (0x3800, [0xee, 0xee, 0xee, 0xee,  0xee, 0xee, 0xee, 0xee,
              0xee, 0xee, 0xee, 0xee,  0xee, 0xee, 0xee, 0xee]),
    (0x7fe0, [0xe0, 0xe1, 0xe2, 0xe3,  0xe4, 0xe5, 0xe6, 0xe7,
              0xe8, 0xe9, 0xea, 0xeb,  0xec, 0xed, 0xee, 0xef,
              0xf0, 0xf1, 0xf2, 0xf3,  0xf4, 0xf5, 0xf6, 0xf7,
              0xf8, 0xf9, 0xfa, 0xfb,  0xfc, 0xfd, 0xfe, 0xff]),
    (0xFFFFFFFFFFFFFFF8, [0x01, 0x02, 0x03, 0x04,  0x05, 0x06, 0x07, 0x08]) ]

/-- The fourth example memory. It is an `abbrev`, so that the rewriting step sees the
image. -/
abbrev storeMemory : Memory := Image.memory storeRegions storeImage

/-! ## Memories of one word at the last instruction address -/

/-- The last four bytes of the address space, readable and executable: the word
`39400001`, `LDRB W1, [X0]`. Nothing is mapped anywhere else, so a load from any address
below the last four bytes fails. -/
abbrev lastLdrbMemory : Memory :=
  Image.memory
    [{ base := 0xFFFFFFFFFFFFFFFC, size := 4,
       permissions := { read := true, write := false, execute := true } }]
    [(0xFFFFFFFFFFFFFFFC, [0x01, 0x00, 0x40, 0x39])]

/-- The last four bytes of the address space, readable and executable: the word
`394003e0`, `LDRB W0, [SP]`. Nothing is mapped anywhere else. -/
abbrev lastLdrbSpMemory : Memory :=
  Image.memory
    [{ base := 0xFFFFFFFFFFFFFFFC, size := 4,
       permissions := { read := true, write := false, execute := true } }]
    [(0xFFFFFFFFFFFFFFFC, [0xe0, 0x03, 0x40, 0x39])]

/-- The last four bytes of the address space, readable and executable: the word
`b4ffffff`, `CBZ XZR` to the address 4 bytes back. Nothing is mapped anywhere else. -/
abbrev lastCbzMemory : Memory :=
  Image.memory
    [{ base := 0xFFFFFFFFFFFFFFFC, size := 4,
       permissions := { read := true, write := false, execute := true } }]
    [(0xFFFFFFFFFFFFFFFC, [0xff, 0xff, 0xff, 0xb4])]

/-- The last four bytes of the address space, readable and executable: the word
`d4207d00`, `BRK #1000`. Nothing is mapped anywhere else. -/
abbrev lastBrkMemory : Memory :=
  Image.memory
    [{ base := 0xFFFFFFFFFFFFFFFC, size := 4,
       permissions := { read := true, write := false, execute := true } }]
    [(0xFFFFFFFFFFFFFFFC, [0x00, 0x7d, 0x20, 0xd4])]

/-- Four bytes at `0xFFFFFFFFFFFFFFF8`, the instruction address before the last one,
readable and executable: the same word `d4207d00`, `BRK #1000`. Nothing is mapped anywhere
else, not the last four bytes either. -/
abbrev nearLastBrkMemory : Memory :=
  Image.memory
    [{ base := 0xFFFFFFFFFFFFFFF8, size := 4,
       permissions := { read := true, write := false, execute := true } }]
    [(0xFFFFFFFFFFFFFFF8, [0x00, 0x7d, 0x20, 0xd4])]

end Silmaril.Machine.AArch64.Step.Examples
