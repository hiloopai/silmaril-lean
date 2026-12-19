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
assembler gives. The script and the assembler are untrusted tooling. That mode needs
Docker, and `make check` does not run it.

The records of this module were copied from the listing by hand.
`tools/aarch64-difftest/litmus/build.sh --check-lean` compares them with it. It needs no
Docker and assembles nothing: it reads this module and the listing as text. It fails unless
every test of the listing has exactly one record here with that `id`, the same `words` in
the same order, a `source` equal to the listing's instruction texts joined by `"; "`, and
the `assembler` of the listing's `# assembler:` line; and unless every record here is a
test of the listing. It also fails when the `.S` files next to the script are not exactly
the files of the listing's `# source:` lines, each with the sha256 recorded there. A record
is read only in one form: a top-level line `def <name> : Litmus where`, then indented field
lines, with `id`, `source`, `assembler` and `words` each on one line. The mode fails on a
line that looks like a record written another way: the type `Litmus` (also qualified,
`AArch64.Litmus`) written in any other place than a binder such as `(t : Litmus)`,
`Litmus.mk`, `with` inside a record, and `{ r with … }` anywhere when `r` is the name of a
record. The `Makefile` runs it with the AArch64 line of
`check-integrations-operational`, so `make check` runs it when the AArch64 modules are
among the targets.

What `--check-lean` does not do: it does not ask Lean for the value of a record, so a
`Litmus` built in a form that none of its line patterns sees is not seen (for example
`def x := r` for a record `r`, with no type written); it does not check
`base`, `data`, `dataImage`, `core` or `expected`; and it does not assemble, so that the
listing is what the assembler gives is the claim of `--check` alone.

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

## The tests `subs-carry-polarity` and `subs-carry-polarity-borrow`

`subs w0, w1, w2`, the word `0x6b020020`: SUBS (shifted register), 32-bit, with `LSL #0`
(`subs_addsub_shift.xml`; Arm ARM C6.2.465). The two tests are the same word on two initial
states: a litmus test is one step from one state, and the rule needs two.

The rule they show: after a subtraction, C = 1 means that there was **no** borrow, and
C = 0 means that there was one. This is the polarity of the carry flag in A64. x86 has the
other one: its CF is 1 after a subtraction that borrowed. The source of that sentence is
this repository's own x86 model, `Silmaril.X86.Flags`, which is not imported here: its
`Silmaril.X86.subFlags` gives SUB and CMP the carry `Silmaril.X86.subBorrow`, "CF of
`x - y`: the borrow out of bit 63", and `Silmaril.X86.subBorrow_eq_spec` proves that this
is `x.toNat < y.toNat`. That model is handwritten from the flag descriptions of the Intel
SDM, for 64-bit operands. The A64 part of the Arm ARM has no prose sentence for the rule;
it follows from the pseudocode. The Operation of SUBS
(`subs_addsub_shift.xml:231-240`) inverts the second operand and adds with carry-in 1:

```
let operand2 : bits(datasize) = NOT ShiftReg{datasize}(m, shift_type, shift_amount);
…
(result, nzcv) = AddWithCarry{datasize}(operand1, operand2, '1');
```

and `AddWithCarry` (`shared_pseudocode.xml:41060-41070`) sets C when the unsigned sum does
not fit:

```
let unsigned_sum : integer = UInt(x) + UInt(y) + UInt(carry_in);
…
let result : bits(N) = unsigned_sum[N-1:0]; // same value as signed_sum[N-1:0]
…
let c : bit = if UInt(result) == unsigned_sum then '0' else '1';
```

For a 32-bit SUBS of `x` and `y` the unsigned sum is `x + (2^32 - 1 - y) + 1`, that is
`x - y + 2^32`, and it does not fit in 32 bits exactly when `y ≤ x`. For all operands this
is `addWithCarry_not_true_c` of `Silmaril.Machine.AArch64.Flags.Thms`. The AArch32 part of
the Arm ARM says it in words about the same pseudocode function (E1.2.2.1.2, p. E1-11478):
"the carry_in and nzcv[1] output in AddWithCarry{N}() calls can act as NOT borrow flags for
subtractions as well as carry flags for additions."

The numbers:

* `subs-carry-polarity`: W1 = `5` and W2 = `3`. `5 - 3 = 2` needs no borrow.
  `5 + 0xFFFFFFFC + 1 = 0x1_00000002`: the result is `2` and the sum passed `2^32`, so
  C = 1. N = 0, Z = 0, V = 0. With the x86 polarity C would be 0.
* `subs-carry-polarity-borrow`: W1 = `3` and W2 = `5`. `3 - 5` borrows.
  `3 + 0xFFFFFFFA + 1 = 0xFFFFFFFE`: the result is `0xFFFFFFFE` and the sum did not pass
  `2^32`, so C = 0. N = 1, Z = 0, V = 0 (`3 - 5 = -2` fits in 32 bits as a signed number).
  With the x86 polarity C would be 1.
* The flags start with each of the four at the opposite of its value after the step:
  N=1 Z=1 C=0 V=1 in the first test and N=0 Z=1 C=1 V=1 in the second. A step that left a
  flag as it was would give a different state. No result is both negative and zero, so no
  ADDS or SUBS gives N = 1 with Z = 1; the four flags are four independent bits of the
  state, and a test may start from any of their values.
* X0 starts as `0x12345678_9ABCDEF0`, and X1 and X2 have junk in their upper halves, as in
  `w-zero-ext`. The 32-bit write clears bits 63:32 of X0: `0x00000000_00000002` and
  `0x00000000_FFFFFFFE`. In the second test a sign-extending write would give
  `0xFFFFFFFF_FFFFFFFE`.

## Register 31: the tests `add-imm-sp-vs-zr`, `-dest`, `-shifted` and `-shifted-dest`

The rule: "In a general-purpose register field the value 31 represents either the current
stack pointer or the zero register, depending on the instruction and the operand
position." (Arm ARM C1.2.6.1, p. C1-351.) The four tests are two instructions, each with 31
in a source operand and in the destination.

* ADD (immediate) (`add_addsub_imm.xml`; Arm ARM C6.2.5, p. C6-1813) takes SP for 31 in
  both places. Its assembler symbols are `<Xd|SP>` and `<Xn|SP>`
  (`add_addsub_imm.xml:105`), and its Operation (`add_addsub_imm.xml:188-197`) reads and
  writes SP:

  ```
  let operand1 : bits(datasize) = if n == 31 then SP{datasize}() else X{datasize}(n);
  …
  if d == 31 then
      SP{64}() = ZeroExtend{64}(result);
  else
      X{datasize}(d) = result;
  ```
* ADD (shifted register) (`add_addsub_shift.xml`; Arm ARM C6.2.6, p. C6-1815) takes the
  zero register for 31 in both places. Its symbols are `<Xd>` and `<Xn>`, the names
  `XdOrXZR` and `XnOrXZR` (`add_addsub_shift.xml:187,195`), and its Operation reads and
  writes with `X{}` only: `let operand1 : bits(datasize) = X{datasize}(n);` and
  `X{datasize}(d) = result;` (`add_addsub_shift.xml:213,219`). The `X{}` getter returns
  zeros for 31, and the setter writes nothing for 31 (`shared_pseudocode.xml:20846-20868`).

Neither instruction writes the flags (`(result, -) = AddWithCarry{…}`), so every test starts
with N=1 Z=0 C=1 V=0 and expects them unchanged. The numbers: SP holds `0x0000FFFF_FFFFFFF0`,
except in `-dest`, where X0 holds it and is the operand. It is a multiple of 16, and adding
16 to it carries into bit 48, so that a 32-bit computation, or one that wraps below bit
48, gives another value.

* `add-imm-sp-vs-zr`, `add x0, sp, #0x10`: SP = `0x0000FFFF_FFFFFFF0`, X0 =
  `0x12345678_9ABCDEF0`. X0 becomes SP + 16 = `0x00010000_00000000`. Register 31 read as
  the zero register would give `0x10`; a 32-bit addition would give `0`. SP is unchanged.
* `add-imm-sp-vs-zr-dest`, `add sp, x0, #0x10`: X0 = `0x0000FFFF_FFFFFFF0`, SP = `0x7FF0`.
  SP becomes `0x00010000_00000000`. A write to 31 that is discarded, as for the zero
  register, would leave SP = `0x7FF0`. X0 is unchanged.
* `add-imm-sp-vs-zr-shifted`, `add x0, xzr, x1`: SP = `0x0000FFFF_FFFFFFF0`, X0 =
  `0x12345678_9ABCDEF0`, X1 = `5`. X0 becomes 0 + 5 = `5`. Register 31 read as SP would give
  `0x0000FFFF_FFFFFFF5`.
* `add-imm-sp-vs-zr-shifted-dest`, `add xzr, x0, x1`: SP = `0x0000FFFF_FFFFFFF0`, X0 =
  `0x7FF0`, X1 = `0x10`. Only the PC changes: the sum `0x8000` is discarded. Register 31
  written as SP would give SP = `0x8000`.

The tests with SP as a source or a destination keep SP a multiple of 16: the model checks
the alignment of SP only for a load or a store with SP as its base
(`Instr.checksSPAlignment`), and none of these four is one.

## The tests `ldr-xzr-fault` and `ldr-xzr-readable`

The rule: a load into the zero register reads memory, although the value is discarded, so
it faults when the bytes may not be read. LDR (immediate) (`ldr_imm_gen.xml`; Arm ARM
C6.2.216, p. C6-2303) reads before it writes the register (`ldr_imm_gen.xml:395-396`):

```
let data : bits(datasize) = Mem{datasize}(address, accdesc);
X{regsize}(t) = ZeroExtend{regsize}(data);
```

and the `X{}` setter writes nothing for 31 (`shared_pseudocode.xml:20846-20868`). The read
is checked against the read permission in `AArch64_S1CheckPermissions`
(`shared_pseudocode.xml:26560-26562`):

```
elsif accdesc.read && s1perms.r == '0' then
    fault.statuscode = Fault_Permission;
    fault.write      = FALSE;
```

(background: Arm ARM D8.4, "Memory access control", p. D8-7755).

Both tests are `ldr xzr, [x0]` with X0 = `0x2000`, SP = `0x0000FFFF_FFFFFFF0`, flags
0000, and eight bytes `11 22 33 44 55 66 77 88` at `0x2000`. In `ldr-xzr-fault` the region
of those bytes has no permission at all, and the outcome is `dataFault`; a load that
skipped the access because the value is discarded would retire. In `ldr-xzr-readable`, the
control, the region may be read, and the instruction retires with only the PC changed;
a model that faults on every `LDR XZR` would give `dataFault`, and one that took 31 for SP
would give SP = `0x88776655_44332211`.

The pair shows that with no permission the load faults and with read permission it does
not. It does not show that the read permission alone decides: a model that allowed a load
from bytes with any of read, write or execute permission would pass both. That case is
`step_ldr_zr_not_readable` of `Silmaril.Machine.AArch64.Step.Examples.Thms`, `LDR XZR` on
bytes that may be written and not read, which gives `dataFault`; the regression file
`tests/semantics/aarch64/Regression.lean` has it through `MState.step_eq_dataFault_iff`.
The faulting region has no permission at all rather than write permission alone because
stage 1 Direct permissions have no setting in which EL0 may write and not read (Arm ARM
D8.4.1.2.1, R_RNGJG, Table D8-63, p. D8-7756), so a program can ask its operating system
for a page with no access and not for a write-only one.

## The tests `outcome-sep-*`: the four outcomes other than `retired`

Each of the four tests ends in one of the outcomes `fetchFault`, `dataFault`, `trapped` and
`unsupported`. Together they show that the model tells the four apart. `fetchFault` and
`dataFault` carry no state: the model says nothing about the registers or the memory after
a fault. `trapped` carries the immediate of BRK and no state.

* `outcome-sep-fetch-fault`, `nop; nop` at `0x1000`, PC = `0x1002`. "If bits [1:0] of the
  PC are not 0b00, there is a misaligned PC." (R_QCCWG) "The execution of an instruction
  with a misaligned PC generates a synchronous PC Alignment exception on that
  instruction." (R_SJLDM; both Arm ARM D1.4.10.1, p. D1-7258.) The four bytes at `0x1002`
  to `0x1005` are mapped and executable: they are the upper half of the first NOP and the
  lower half of the second, `03 d5 1f 20`, the word `0x201fd503` (instruction words are
  little-endian, Arm ARM B2.9.2, p. B2-316). So the fault comes from the alignment alone. A
  model without the alignment check would fetch that word, which does not decode, and give
  `unsupported 0x201fd503`.
* `outcome-sep-data-fault`, `str x1, [x0]`: X0 = `0x2000`, X1 = `0x11223344_55667788`, and
  eight bytes `AA` at `0x2000` in a region that may be read and not written. STR
  (immediate) (`str_imm_gen.xml`; Arm ARM C6.2.415, p. C6-2728) reads X1 and writes it to
  memory (`str_imm_gen.xml:392,395`: `data = X{datasize}(t);` and
  `Mem{datasize}(address, accdesc) = data;`), and the write is checked against the write
  permission (`shared_pseudocode.xml:26563-26565`: `elsif accdesc.write && s1perms.w ==
  '0' then` … `fault.write = TRUE;`). The outcome is `dataFault`; a model that ignored the
  write permission would retire with the bytes written. The bytes may be read, so the
  fault comes from the write permission and not from a missing region.
* `outcome-sep-trapped`, `brk #0x3e8`: BRK (`brk.xml`; Arm ARM C6.2.49, p. C6-1887) takes
  `let comment : bits(16) = imm16;` (`brk.xml:76`) and its Operation is
  `AArch64_SoftwareBreakpoint(comment);` (`brk.xml:95`). The exception records the
  immediate in `ISS[15:0]` (Arm ARM D2.7.3.1, Table D2-7, p. D2-7295). The outcome is
  `trapped 1000`; `1000` is not `0`, so a model that dropped the immediate would give
  another value.
* `outcome-sep-unsupported`, `add v0.4s, v1.4s, v2.4s`, the word `0x4ea28420`: ADD
  (vector) (`add_advsimd.xml`; Arm ARM C7.2.2, p. C7-2943), in the encoding class "Data
  Processing – Scalar Floating-Point and Advanced SIMD" (Arm ARM C4.1, p. C4-831). The
  model leaves SIMD and floating point out, and its `decode` gives `none` for the word, so
  the outcome is `unsupported 0x4ea28420`. That is no claim about the instruction, and in
  particular not a claim that it is undefined or raises SIGILL. The instruction executes on
  an implementation with FEAT_AdvSIMD when EL0 access is enabled (as under Linux).
  FEAT_AdvSIMD is OPTIONAL from Armv8.0 (Arm ARM A2.2, p. A2-89; `add_advsimd.xml:124`),
  and an implementation without it treats the encoding as UNDEFINED
  (`add_advsimd.xml:185`). With it, EL0 access can be trapped by `CPACR_EL1.FPEN` (Arm ARM
  D24.2.35, p. D24-8585; the Operation calls `AArch64_CheckFPAdvSIMDEnabled()`,
  `add_advsimd.xml:307`, which calls `AArch64_CheckFPEnabled()`,
  `shared_pseudocode.xml:12706-12714`, which checks `CPACR_EL1().FPEN`,
  `shared_pseudocode.xml:12757-12768`).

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
  /-- The instruction text of the test, as the pinned listing prints it; the texts of
  several instructions are joined by `"; "`. The file `tools/aarch64-difftest/litmus/<id>.S`
  holds the same instructions, with comments. `build.sh --check-lean` compares this string
  with the listing, and not with the file. -/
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

/-! ## The tests `subs-carry-polarity` and `subs-carry-polarity-borrow` -/

/-- Before: X0 = `0x123456789ABCDEF0`, X1 = `0xAAAAAAAA00000005`, X2 = `0xBBBBBBBB00000003`,
flags N=1 Z=1 C=0 V=1, PC = `0x1000`; everything else zero.

W1 = 5 and W2 = 3. The module documentation says why these numbers were chosen. -/
def subsCarryPolarityBefore : State :=
  ((({ regs := fun _ => 0#64, sp := 0#64, pc := 0x1000#64,
       nzcv := ⟨true, true, false, true⟩ } : State).writeX .w64 0#5
    0x123456789ABCDEF0#64).writeX .w64 1#5 0xAAAAAAAA00000005#64).writeX .w64 2#5
    0xBBBBBBBB00000003#64

/-- After: as before with X0 = `0x0000000000000002` (a **64-bit** write of that literal),
flags N=0 Z=0 C=1 V=0 and PC = `0x1004`.

W1 - W2 is `5 - 3 = 2`, computed as `AddWithCarry{32}(5, NOT 3, '1')`
(`subs_addsub_shift.xml:231-240`, `shared_pseudocode.xml:41060-41070`): the unsigned sum is
`5 + 0xFFFFFFFC + 1 = 0x1_00000002`, so the result is `2` and C = 1; the result is not
negative and not zero, so N = 0 and Z = 0; the signed sum `5 + (-4) + 1 = 2` is the result,
so V = 0. The expected X0 is written with a 64-bit write of all 64 bits and the expected
flags as four literals, so that neither goes through the model's 32-bit write or its
`addWithCarry`. The PC is `0x1000 + 4` (Arm ARM D7.2.1, p. D7-7640). -/
def subsCarryPolarityAfter : State :=
  ((subsCarryPolarityBefore.writeX .w64 0#5 0x0000000000000002#64).setNZCV
    ⟨false, false, true, false⟩).setPC 0x1004#64

/-- The litmus test `subs-carry-polarity`: `subs w0, w1, w2`, the word `0x6b020020`, at
`0x1000`, with no data, on W1 = 5 and W2 = 3. The expected outcome is that the instruction
retires in `subsCarryPolarityAfter` with the memory unchanged: C = 1, no borrow.

Source: `tools/aarch64-difftest/litmus/subs-carry-polarity.S`; words:
`tools/aarch64-difftest/litmus/pinned/words.txt`, `subs-carry-polarity`, offset `0x00`,
assembled with `GNU assembler (GNU Binutils for Debian) 2.44`. -/
def subsCarryPolarity : Litmus where
  id := "subs-carry-polarity"
  source := "subs w0, w1, w2"
  assembler := "GNU assembler (GNU Binutils for Debian) 2.44"
  words := [0x6b020020#32]
  base := 0x1000#64
  data := []
  dataImage := []
  core := subsCarryPolarityBefore
  expected := fun memory => .retired ⟨subsCarryPolarityAfter, memory⟩

/-- Before: X0 = `0x123456789ABCDEF0`, X1 = `0xAAAAAAAA00000003`, X2 = `0xBBBBBBBB00000005`,
flags N=0 Z=1 C=1 V=1, PC = `0x1000`; everything else zero.

W1 = 3 and W2 = 5: the operands of `subsCarryPolarityBefore`, exchanged. -/
def subsCarryPolarityBorrowBefore : State :=
  ((({ regs := fun _ => 0#64, sp := 0#64, pc := 0x1000#64,
       nzcv := ⟨false, true, true, true⟩ } : State).writeX .w64 0#5
    0x123456789ABCDEF0#64).writeX .w64 1#5 0xAAAAAAAA00000003#64).writeX .w64 2#5
    0xBBBBBBBB00000005#64

/-- After: as before with X0 = `0x00000000FFFFFFFE` (a **64-bit** write of that literal),
flags N=1 Z=0 C=0 V=0 and PC = `0x1004`.

W1 - W2 is `3 - 5`, computed as `AddWithCarry{32}(3, NOT 5, '1')`: the unsigned sum is
`3 + 0xFFFFFFFA + 1 = 0xFFFFFFFE`, which fits in 32 bits, so the result is `0xFFFFFFFE` and
C = 0; bit 31 of the result is set, so N = 1; the result is not zero, so Z = 0; the signed
sum `3 + (-6) + 1 = -2` is the result read as a signed number, so V = 0. The 32-bit write
of the result clears bits 63:32 of X0 (Arm ARM C1.2.6.1, p. C1-351). As in
`subsCarryPolarityAfter`, the expected X0 and flags are literals. -/
def subsCarryPolarityBorrowAfter : State :=
  ((subsCarryPolarityBorrowBefore.writeX .w64 0#5 0x00000000FFFFFFFE#64).setNZCV
    ⟨true, false, false, false⟩).setPC 0x1004#64

/-- The litmus test `subs-carry-polarity-borrow`: `subs w0, w1, w2`, the word `0x6b020020`,
at `0x1000`, with no data, on W1 = 3 and W2 = 5. The expected outcome is that the
instruction retires in `subsCarryPolarityBorrowAfter` with the memory unchanged: C = 0, a
borrow.

Source: `tools/aarch64-difftest/litmus/subs-carry-polarity-borrow.S`; words:
`tools/aarch64-difftest/litmus/pinned/words.txt`, `subs-carry-polarity-borrow`, offset
`0x00`, assembled with `GNU assembler (GNU Binutils for Debian) 2.44`. -/
def subsCarryPolarityBorrow : Litmus where
  id := "subs-carry-polarity-borrow"
  source := "subs w0, w1, w2"
  assembler := "GNU assembler (GNU Binutils for Debian) 2.44"
  words := [0x6b020020#32]
  base := 0x1000#64
  data := []
  dataImage := []
  core := subsCarryPolarityBorrowBefore
  expected := fun memory => .retired ⟨subsCarryPolarityBorrowAfter, memory⟩

/-! ## Register 31: the tests `add-imm-sp-vs-zr`, `-dest`, `-shifted` and `-shifted-dest` -/

/-- Before: SP = `0x0000FFFFFFFFFFF0`, X0 = `0x123456789ABCDEF0`, flags N=1 Z=0 C=1 V=0,
PC = `0x1000`; everything else zero.

The module documentation says why these numbers were chosen. -/
def addImmSpVsZrBefore : State :=
  ({ regs := fun _ => 0#64, sp := 0x0000FFFFFFFFFFF0#64, pc := 0x1000#64,
     nzcv := ⟨true, false, true, false⟩ } : State).writeX .w64 0#5 0x123456789ABCDEF0#64

/-- After: as before with X0 = `0x0001000000000000` (a **64-bit** write of that literal) and
PC = `0x1004`.

Register 31 in the first source operand of ADD (immediate) is SP
(`add_addsub_imm.xml:188`): `0x0000FFFFFFFFFFF0 + 0x10 = 0x0001000000000000`, a carry into
bit 48. SP and the flags are unchanged. The expected value is written as a 64-bit literal,
so that it does not go through the model's addition. The PC is `0x1000 + 4` (Arm ARM
D7.2.1, p. D7-7640). -/
def addImmSpVsZrAfter : State :=
  (addImmSpVsZrBefore.writeX .w64 0#5 0x0001000000000000#64).setPC 0x1004#64

/-- The litmus test `add-imm-sp-vs-zr`: `add x0, sp, #0x10`, the word `0x910043e0`, at
`0x1000`, with no data. The expected outcome is that the instruction retires in
`addImmSpVsZrAfter` with the memory unchanged: X0 = SP + 16.

Source: `tools/aarch64-difftest/litmus/add-imm-sp-vs-zr.S`; words:
`tools/aarch64-difftest/litmus/pinned/words.txt`, `add-imm-sp-vs-zr`, offset `0x00`,
assembled with `GNU assembler (GNU Binutils for Debian) 2.44`. -/
def addImmSpVsZr : Litmus where
  id := "add-imm-sp-vs-zr"
  source := "add x0, sp, #0x10"
  assembler := "GNU assembler (GNU Binutils for Debian) 2.44"
  words := [0x910043e0#32]
  base := 0x1000#64
  data := []
  dataImage := []
  core := addImmSpVsZrBefore
  expected := fun memory => .retired ⟨addImmSpVsZrAfter, memory⟩

/-- Before: SP = `0x7FF0`, X0 = `0x0000FFFFFFFFFFF0`, flags N=1 Z=0 C=1 V=0, PC = `0x1000`;
everything else zero. -/
def addImmSpVsZrDestBefore : State :=
  ({ regs := fun _ => 0#64, sp := 0x7FF0#64, pc := 0x1000#64,
     nzcv := ⟨true, false, true, false⟩ } : State).writeX .w64 0#5 0x0000FFFFFFFFFFF0#64

/-- After: as before with SP = `0x0001000000000000` (a literal in a structure update) and
PC = `0x1004`.

Register 31 as the destination of ADD (immediate) is SP (`add_addsub_imm.xml:194-195`:
`SP{64}() = ZeroExtend{64}(result);`): `0x0000FFFFFFFFFFF0 + 0x10 = 0x0001000000000000`.
X0 and the flags are unchanged. -/
def addImmSpVsZrDestAfter : State :=
  { addImmSpVsZrDestBefore.setPC 0x1004#64 with sp := 0x0001000000000000#64 }

/-- The litmus test `add-imm-sp-vs-zr-dest`: `add sp, x0, #0x10`, the word `0x9100401f`, at
`0x1000`, with no data. The expected outcome is that the instruction retires in
`addImmSpVsZrDestAfter` with the memory unchanged: SP = X0 + 16.

Source: `tools/aarch64-difftest/litmus/add-imm-sp-vs-zr-dest.S`; words:
`tools/aarch64-difftest/litmus/pinned/words.txt`, `add-imm-sp-vs-zr-dest`, offset `0x00`,
assembled with `GNU assembler (GNU Binutils for Debian) 2.44`. -/
def addImmSpVsZrDest : Litmus where
  id := "add-imm-sp-vs-zr-dest"
  source := "add sp, x0, #0x10"
  assembler := "GNU assembler (GNU Binutils for Debian) 2.44"
  words := [0x9100401f#32]
  base := 0x1000#64
  data := []
  dataImage := []
  core := addImmSpVsZrDestBefore
  expected := fun memory => .retired ⟨addImmSpVsZrDestAfter, memory⟩

/-- Before: SP = `0x0000FFFFFFFFFFF0`, X0 = `0x123456789ABCDEF0`, X1 = `5`, flags N=1 Z=0
C=1 V=0, PC = `0x1000`; everything else zero. -/
def addImmSpVsZrShiftedBefore : State :=
  (({ regs := fun _ => 0#64, sp := 0x0000FFFFFFFFFFF0#64, pc := 0x1000#64,
      nzcv := ⟨true, false, true, false⟩ } : State).writeX .w64 0#5
    0x123456789ABCDEF0#64).writeX .w64 1#5 0x0000000000000005#64

/-- After: as before with X0 = `0x0000000000000005` (a **64-bit** write of that literal) and
PC = `0x1004`.

Register 31 in the first source operand of ADD (shifted register) is the zero register
(`add_addsub_shift.xml:213`, and the `X{}` getter, `shared_pseudocode.xml:20862-20866`):
`0 + 5 = 5`. SP, X1 and the flags are unchanged. -/
def addImmSpVsZrShiftedAfter : State :=
  (addImmSpVsZrShiftedBefore.writeX .w64 0#5 0x0000000000000005#64).setPC 0x1004#64

/-- The litmus test `add-imm-sp-vs-zr-shifted`: `add x0, xzr, x1`, the word `0x8b0103e0`, at
`0x1000`, with no data. The expected outcome is that the instruction retires in
`addImmSpVsZrShiftedAfter` with the memory unchanged: X0 = 0 + X1.

Source: `tools/aarch64-difftest/litmus/add-imm-sp-vs-zr-shifted.S`; words:
`tools/aarch64-difftest/litmus/pinned/words.txt`, `add-imm-sp-vs-zr-shifted`, offset `0x00`,
assembled with `GNU assembler (GNU Binutils for Debian) 2.44`. -/
def addImmSpVsZrShifted : Litmus where
  id := "add-imm-sp-vs-zr-shifted"
  source := "add x0, xzr, x1"
  assembler := "GNU assembler (GNU Binutils for Debian) 2.44"
  words := [0x8b0103e0#32]
  base := 0x1000#64
  data := []
  dataImage := []
  core := addImmSpVsZrShiftedBefore
  expected := fun memory => .retired ⟨addImmSpVsZrShiftedAfter, memory⟩

/-- Before: SP = `0x0000FFFFFFFFFFF0`, X0 = `0x7FF0`, X1 = `0x10`, flags N=1 Z=0 C=1 V=0,
PC = `0x1000`; everything else zero. -/
def addImmSpVsZrShiftedDestBefore : State :=
  (({ regs := fun _ => 0#64, sp := 0x0000FFFFFFFFFFF0#64, pc := 0x1000#64,
      nzcv := ⟨true, false, true, false⟩ } : State).writeX .w64 0#5
    0x0000000000007FF0#64).writeX .w64 1#5 0x0000000000000010#64

/-- After: as before with PC = `0x1004` and nothing else changed.

Register 31 as the destination of ADD (shifted register) is the zero register
(`add_addsub_shift.xml:219`: `X{datasize}(d) = result;`), and the `X{}` setter writes
nothing for 31 (`shared_pseudocode.xml:20852-20854`): the sum `0x7FF0 + 0x10 = 0x8000` is
discarded. SP, X0, X1 and the flags are unchanged. -/
def addImmSpVsZrShiftedDestAfter : State :=
  addImmSpVsZrShiftedDestBefore.setPC 0x1004#64

/-- The litmus test `add-imm-sp-vs-zr-shifted-dest`: `add xzr, x0, x1`, the word
`0x8b01001f`, at `0x1000`, with no data. The expected outcome is that the instruction
retires in `addImmSpVsZrShiftedDestAfter` with the memory unchanged: only the PC changes.

Source: `tools/aarch64-difftest/litmus/add-imm-sp-vs-zr-shifted-dest.S`; words:
`tools/aarch64-difftest/litmus/pinned/words.txt`, `add-imm-sp-vs-zr-shifted-dest`, offset
`0x00`, assembled with `GNU assembler (GNU Binutils for Debian) 2.44`. -/
def addImmSpVsZrShiftedDest : Litmus where
  id := "add-imm-sp-vs-zr-shifted-dest"
  source := "add xzr, x0, x1"
  assembler := "GNU assembler (GNU Binutils for Debian) 2.44"
  words := [0x8b01001f#32]
  base := 0x1000#64
  data := []
  dataImage := []
  core := addImmSpVsZrShiftedDestBefore
  expected := fun memory => .retired ⟨addImmSpVsZrShiftedDestAfter, memory⟩

/-! ## The tests `ldr-xzr-fault` and `ldr-xzr-readable` -/

/-- Before, for both tests: SP = `0x0000FFFFFFFFFFF0`, X0 = `0x2000`, flags N=0 Z=0 C=0 V=0,
PC = `0x1000`; everything else zero. -/
def ldrXzrFaultBefore : State :=
  ({ regs := fun _ => 0#64, sp := 0x0000FFFFFFFFFFF0#64, pc := 0x1000#64,
     nzcv := ⟨false, false, false, false⟩ } : State).writeX .w64 0#5 0x0000000000002000#64

/-- The litmus test `ldr-xzr-fault`: `ldr xzr, [x0]`, the word `0xf940001f`, at `0x1000`,
with X0 = `0x2000` and eight bytes `11 22 33 44 55 66 77 88` at `0x2000` in a region with
no permission. The expected outcome is `dataFault`: the load reads although its value is
discarded (`ldr_imm_gen.xml:395-396`), and the read is not permitted
(`shared_pseudocode.xml:26560-26562`).

Source: `tools/aarch64-difftest/litmus/ldr-xzr-fault.S`; words:
`tools/aarch64-difftest/litmus/pinned/words.txt`, `ldr-xzr-fault`, offset `0x00`, assembled
with `GNU assembler (GNU Binutils for Debian) 2.44`. -/
def ldrXzrFault : Litmus where
  id := "ldr-xzr-fault"
  source := "ldr xzr, [x0]"
  assembler := "GNU assembler (GNU Binutils for Debian) 2.44"
  words := [0xf940001f#32]
  base := 0x1000#64
  data := [{ base := 0x2000, size := 8, permissions := ⟨false, false, false⟩ }]
  dataImage := [(0x2000, [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88])]
  core := ldrXzrFaultBefore
  expected := fun _ => .dataFault

/-- After `ldr-xzr-readable`: as `ldrXzrFaultBefore` with PC = `0x1004` and nothing else
changed. The eight bytes load as `0x8877665544332211` (least significant first), and the
`X{}` setter writes nothing for 31 (`shared_pseudocode.xml:20852-20854`): X0, SP and the
flags are unchanged. -/
def ldrXzrReadableAfter : State :=
  ldrXzrFaultBefore.setPC 0x1004#64

/-- The litmus test `ldr-xzr-readable`, the control of `ldr-xzr-fault`: the same word and the
same registers and bytes, in a region that may be read. The expected outcome is that the
instruction retires in `ldrXzrReadableAfter` with the memory unchanged: only the PC
changes.

Source: `tools/aarch64-difftest/litmus/ldr-xzr-readable.S`; words:
`tools/aarch64-difftest/litmus/pinned/words.txt`, `ldr-xzr-readable`, offset `0x00`,
assembled with `GNU assembler (GNU Binutils for Debian) 2.44`. -/
def ldrXzrReadable : Litmus where
  id := "ldr-xzr-readable"
  source := "ldr xzr, [x0]"
  assembler := "GNU assembler (GNU Binutils for Debian) 2.44"
  words := [0xf940001f#32]
  base := 0x1000#64
  data := [{ base := 0x2000, size := 8, permissions := ⟨true, false, false⟩ }]
  dataImage := [(0x2000, [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88])]
  core := ldrXzrFaultBefore
  expected := fun memory => .retired ⟨ldrXzrReadableAfter, memory⟩

/-! ## The tests `outcome-sep-*` -/

/-- Before: SP = `0x0000FFFFFFFFFFF0`, flags N=0 Z=0 C=0 V=0, PC = `0x1002`, two bytes past
the first word; everything else zero. -/
def outcomeSepFetchFaultBefore : State :=
  { regs := fun _ => 0#64, sp := 0x0000FFFFFFFFFFF0#64, pc := 0x1002#64,
    nzcv := ⟨false, false, false, false⟩ }

/-- The litmus test `outcome-sep-fetch-fault`: `nop; nop`, the words `0xd503201f` twice, at
`0x1000`, with no data, and the PC at `0x1002`. The expected outcome is `fetchFault`: bits
[1:0] of the PC are `0b10` (R_QCCWG, R_SJLDM, Arm ARM D1.4.10.1, p. D1-7258). The four
bytes at the PC are mapped and executable.

Source: `tools/aarch64-difftest/litmus/outcome-sep-fetch-fault.S`; words:
`tools/aarch64-difftest/litmus/pinned/words.txt`, `outcome-sep-fetch-fault`, offsets `0x00`
and `0x04`, assembled with `GNU assembler (GNU Binutils for Debian) 2.44`. -/
def outcomeSepFetchFault : Litmus where
  id := "outcome-sep-fetch-fault"
  source := "nop; nop"
  assembler := "GNU assembler (GNU Binutils for Debian) 2.44"
  words := [0xd503201f#32, 0xd503201f#32]
  base := 0x1000#64
  data := []
  dataImage := []
  core := outcomeSepFetchFaultBefore
  expected := fun _ => .fetchFault

/-- Before: SP = `0x0000FFFFFFFFFFF0`, X0 = `0x2000`, X1 = `0x1122334455667788`, flags
N=0 Z=0 C=0 V=0, PC = `0x1000`; everything else zero. -/
def outcomeSepDataFaultBefore : State :=
  (({ regs := fun _ => 0#64, sp := 0x0000FFFFFFFFFFF0#64, pc := 0x1000#64,
      nzcv := ⟨false, false, false, false⟩ } : State).writeX .w64 0#5
    0x0000000000002000#64).writeX .w64 1#5 0x1122334455667788#64

/-- The litmus test `outcome-sep-data-fault`: `str x1, [x0]`, the word `0xf9000001`, at
`0x1000`, with X0 = `0x2000` and eight bytes `AA` at `0x2000` in a region that may be read
and not written. The expected outcome is `dataFault`: the write is not permitted
(`shared_pseudocode.xml:26563-26565`).

Source: `tools/aarch64-difftest/litmus/outcome-sep-data-fault.S`; words:
`tools/aarch64-difftest/litmus/pinned/words.txt`, `outcome-sep-data-fault`, offset `0x00`,
assembled with `GNU assembler (GNU Binutils for Debian) 2.44`. -/
def outcomeSepDataFault : Litmus where
  id := "outcome-sep-data-fault"
  source := "str x1, [x0]"
  assembler := "GNU assembler (GNU Binutils for Debian) 2.44"
  words := [0xf9000001#32]
  base := 0x1000#64
  data := [{ base := 0x2000, size := 8, permissions := ⟨true, false, false⟩ }]
  dataImage := [(0x2000, [0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA])]
  core := outcomeSepDataFaultBefore
  expected := fun _ => .dataFault

/-- Before: SP = `0x0000FFFFFFFFFFF0`, flags N=0 Z=0 C=0 V=0, PC = `0x1000`; everything else
zero. -/
def outcomeSepTrappedBefore : State :=
  { regs := fun _ => 0#64, sp := 0x0000FFFFFFFFFFF0#64, pc := 0x1000#64,
    nzcv := ⟨false, false, false, false⟩ }

/-- The litmus test `outcome-sep-trapped`: `brk #0x3e8`, the word `0xd4207d00`, at `0x1000`,
with no data. The expected outcome is `trapped 1000`: the immediate `0x3e8 = 1000` of BRK
(`brk.xml:76,95`; Arm ARM D2.7.3.1, Table D2-7, p. D2-7295).

Source: `tools/aarch64-difftest/litmus/outcome-sep-trapped.S`; words:
`tools/aarch64-difftest/litmus/pinned/words.txt`, `outcome-sep-trapped`, offset `0x00`,
assembled with `GNU assembler (GNU Binutils for Debian) 2.44`. -/
def outcomeSepTrapped : Litmus where
  id := "outcome-sep-trapped"
  source := "brk #0x3e8"
  assembler := "GNU assembler (GNU Binutils for Debian) 2.44"
  words := [0xd4207d00#32]
  base := 0x1000#64
  data := []
  dataImage := []
  core := outcomeSepTrappedBefore
  expected := fun _ => .trapped 1000#16

/-- Before: SP = `0x0000FFFFFFFFFFF0`, flags N=0 Z=0 C=0 V=0, PC = `0x1000`; everything else
zero. -/
def outcomeSepUnsupportedBefore : State :=
  { regs := fun _ => 0#64, sp := 0x0000FFFFFFFFFFF0#64, pc := 0x1000#64,
    nzcv := ⟨false, false, false, false⟩ }

/-- The litmus test `outcome-sep-unsupported`: `add v0.4s, v1.4s, v2.4s`, the word
`0x4ea28420`, at `0x1000`, with no data. The expected outcome is `unsupported 0x4ea28420`:
the model does not decode Advanced SIMD. That is no claim about the instruction: on an
implementation with FEAT_AdvSIMD, with EL0 access enabled, it executes; it is not a claim
that the instruction raises SIGILL.

Source: `tools/aarch64-difftest/litmus/outcome-sep-unsupported.S`; words:
`tools/aarch64-difftest/litmus/pinned/words.txt`, `outcome-sep-unsupported`, offset `0x00`,
assembled with `GNU assembler (GNU Binutils for Debian) 2.44`. -/
def outcomeSepUnsupported : Litmus where
  id := "outcome-sep-unsupported"
  source := "add v0.4s, v1.4s, v2.4s"
  assembler := "GNU assembler (GNU Binutils for Debian) 2.44"
  words := [0x4ea28420#32]
  base := 0x1000#64
  data := []
  dataImage := []
  core := outcomeSepUnsupportedBefore
  expected := fun _ => .unsupported 0x4ea28420#32

end Silmaril.Machine.AArch64
