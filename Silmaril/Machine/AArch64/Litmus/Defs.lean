module

public import Silmaril.Machine.AArch64.Step.Defs
public import Silmaril.Machine.AArch64.Memory.Image.Defs

/-!
# AArch64 litmus tests: one instruction, one rule of the architecture

A litmus test here is a single instruction, chosen to show one rule of the architecture,
with everything needed to run it and to judge the result: pinned 32-bit little-endian
words, an initial state, an expected `Outcome` (for a test that retires, the expected final
state), an ID, and the provenance (source and assembler). The structure `Litmus` has one
field for each:

* `id`: the name of the test, which is also the name of its assembly file.
* `words`: the instruction words. They are stored little-endian, four bytes for each word,
  the least significant first (`wordsBytes`; Arm ARM DDI 0487 M.d, B2.9.2, p. B2-316).
* `base`, `data`, `dataImage`, `core`: the initial state: where the words are, the data
  regions and their bytes, and the registers, SP, PC and flags.
* `expected`: the expected `Outcome` of one step. For a test that retires it holds the
  expected final state.
* `source`, `assembler`: the provenance: the assembly text and the assembler that turned
  it into `words`.

`Litmus.Passes` says that one step of the machine
(`Silmaril.Machine.AArch64.Step.Defs`) from the initial state gives the expected outcome.
The statements are in `Silmaril.Machine.AArch64.Litmus.Thms`.

## How the words are pinned

The assembly of test `<id>` is `tools/aarch64-difftest/litmus/<id>.S`. The script
`tools/aarch64-difftest/litmus/build.sh` assembles every such file and prints the words;
`tools/aarch64-difftest/litmus/pinned/words.txt` is that listing, and
`tools/aarch64-difftest/litmus/build.sh --check` says whether the listing is still what the
assembler gives. The script and the assembler are untrusted tooling. The script needs
Docker, and `make check` does not run it. No tool compares the `words` written in this
module with the listing: they were copied by hand.

## Why `expected` takes the memory

An `Outcome` that retires holds a machine state, and a machine state holds the memory after
the step. The memory of a test is built from its other fields (`Litmus.memory`), so the
expected outcome is given as a function of the memory before the step. For an instruction
that does not store, the function puts that memory in the expected state unchanged.

## The test `w-zero-ext`

`add w0, w1, w2`, the word `0x0b020020`: ADD (shifted register), 32-bit, with `LSL #0`
(`add_addsub_shift.xml`; Arm ARM C6.2.6). The rule it shows: "When the data size is 32
bits, the lower 32 bits of the register are used and the upper 32 bits are ignored on a
read and cleared to zero on a write." (Arm ARM C1.2.6.1, p. C1-351.) In the pseudocode this
is the `X{}` accessor (`shared_pseudocode.xml:20846-20868`): the setter does
`_R[[n]] = ZeroExtend{64}(value);` and the getter returns `_R[[n]][rw-1:0]`.

The numbers are chosen so that a different behaviour gives a different result:

* W1 = `0x7FFFFFFF` and W2 = `1`, so the 32-bit sum is `0x80000000`, with bit 31 set.
  Zero-extension gives `0x00000000_80000000` and sign-extension would give
  `0xFFFFFFFF_80000000`.
* X0 starts as `0x12345678_9ABCDEF0`, with a non-zero upper half. A write that kept bits
  63:32 would give `0x12345678_80000000`.
* X1 = `0xAAAAAAAA_7FFFFFFF` and X2 = `0xBBBBBBBB_00000001` have junk in their upper
  halves. The 64-bit instruction, `add x0, x1, x2`, would give X0 = `0x66666665_80000000`.
  The junk does not test the "ignored on a read" half of the rule: the low 32 bits of a
  sum do not depend on the upper bits of the operands, so a 64-bit read followed by the
  32-bit write would give the same X0.
* The flags start as N=1 Z=0 C=1 V=0. ADD does not write them
  (`add_addsub_shift.xml:213-219`: `(result, -) = AddWithCarry{datasize}(operand1,
  operand2, '0');`), so they must be the same after the step. An ADDS of these operands
  would give N=1 Z=0 C=0 V=1.

## Limits, and what is not claimed

* A litmus test is one step of this model. Nothing here runs the word on hardware or on
  another model.
* The code address `0x1000`, the permissions of the code region (readable and executable)
  and the zeros in the registers that the test does not name are choices of this model.
* The limits of the step apply: Armv8.0, EL0, no exceptions, no interrupts
  (`Silmaril.Machine.AArch64.Step.Defs`).
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

open Silmaril.Process (Memory Region)

/-! ## Litmus tests -/

/-- A single-instruction litmus test: pinned words, initial state, expected outcome, with
its ID and provenance. -/
structure Litmus where
  /-- The name of the test, for example `w-zero-ext`. -/
  id : String
  /-- The instruction text of the test, as the pinned listing prints it. The file
  `tools/aarch64-difftest/litmus/<id>.S` holds the same instruction, with comments. No tool
  compares this string with the file. -/
  source : String
  /-- The assembler that produced `words` (first line of `as --version`). -/
  assembler : String
  /-- The 32-bit instruction words, as pinned in
  `tools/aarch64-difftest/litmus/pinned/words.txt`. -/
  words : List (BitVec 32)
  /-- The address of the first word. The initial PC is a field of `core` and is not tied
  to `base`: a test may start elsewhere, for example at a misaligned PC. -/
  base : BitVec 64
  /-- Data regions and their bytes, beside the code. -/
  data : List Region
  /-- The bytes of the data regions, as an image. -/
  dataImage : Image
  /-- Registers, SP, PC and flags before the step. -/
  core : State
  /-- The expected outcome, given the memory before the step. -/
  expected : Memory → Outcome

namespace Litmus

/-- The regions of the test's memory: the code first, `4 * words.length` bytes at `base`,
readable and executable and not writable, then the data regions as given. The permissions
of the code are a choice of this model; a fetch needs execute permission only. -/
def regions (t : Litmus) : List Region :=
  { base := t.base.toNat, size := 4 * t.words.length,
    permissions := { read := true, write := false, execute := true } } :: t.data

/-- The bytes of the test's memory: the bytes of the words at `base`, each word least
significant byte first (`wordsBytes`), in front of the data bytes. -/
def image (t : Litmus) : Image :=
  (t.base.toNat, wordsBytes t.words) :: t.dataImage

/-- The memory before the step. It is an `abbrev`, so that the rewriting step of the recipe
of `Silmaril.Machine.AArch64.Memory.Image.Thms` sees the image. -/
abbrev memory (t : Litmus) : Memory := Image.memory t.regions t.image

/-- The machine state before the step: the registers of the test and its memory. -/
def initial (t : Litmus) : MState := ⟨t.core, t.memory⟩

/-- One step from the initial state gives the expected outcome. -/
def Passes (t : Litmus) : Prop := t.initial.step = t.expected t.memory

end Litmus

/-! ## The test `w-zero-ext` -/

/-- Before: X0 = `0x123456789ABCDEF0`, X1 = `0xAAAAAAAA7FFFFFFF`, X2 = `0xBBBBBBBB00000001`,
flags N=1 Z=0 C=1 V=0, PC = `0x1000`; everything else zero.

The module documentation says why these numbers were chosen. -/
def wZeroExtBefore : State :=
  ((({ regs := fun _ => 0#64, sp := 0#64, pc := 0x1000#64,
       nzcv := ⟨true, false, true, false⟩ } : State).writeX .w64 0#5
    0x123456789ABCDEF0#64).writeX .w64 1#5 0xAAAAAAAA7FFFFFFF#64).writeX .w64 2#5
    0xBBBBBBBB00000001#64

/-- After: as before with X0 = `0x0000000080000000` (a **64-bit** write of that literal)
and PC = `0x1004`.

W1 + W2 is `0x7FFFFFFF + 1 = 0x80000000`, and the 32-bit write of the result clears bits
63:32 of X0 (Arm ARM C1.2.6.1, p. C1-351). The expected value is written here with a 64-bit
write of all 64 bits, so that it does not go through the 32-bit write it is evidence for.
The PC is `0x1000 + 4` (Arm ARM D7.2.1, p. D7-7640). -/
def wZeroExtAfter : State :=
  (wZeroExtBefore.writeX .w64 0#5 0x0000000080000000#64).setPC 0x1004#64

/-- The litmus test `w-zero-ext`: `add w0, w1, w2`, the word `0x0b020020`, at `0x1000`, with
no data. The expected outcome is that the instruction retires in `wZeroExtAfter` with the
memory unchanged.

Source: `tools/aarch64-difftest/litmus/w-zero-ext.S`; words:
`tools/aarch64-difftest/litmus/pinned/words.txt`, `w-zero-ext`, offset `0x00`, assembled
with `GNU assembler (GNU Binutils for Debian) 2.44`. -/
def wZeroExt : Litmus where
  id := "w-zero-ext"
  source := "add w0, w1, w2"
  assembler := "GNU assembler (GNU Binutils for Debian) 2.44"
  words := [0x0b020020#32]
  base := 0x1000#64
  data := []
  dataImage := []
  core := wZeroExtBefore
  expected := fun memory => .retired ⟨wZeroExtAfter, memory⟩

end Silmaril.Machine.AArch64
