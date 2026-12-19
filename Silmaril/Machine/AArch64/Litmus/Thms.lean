module

public import Silmaril.Machine.AArch64.Litmus.Defs
public import Silmaril.Machine.AArch64.Step.Thms
public import Silmaril.Machine.AArch64.Decode.Thms
public import Silmaril.Machine.AArch64.State.Thms

/-!
# AArch64 litmus tests: the statements

Statements about `Silmaril.Machine.AArch64.Litmus.Defs`. That module says what a litmus
test is here, how its words are pinned, and why the numbers of each test were chosen.

The suite has five tests by name, and thirteen records:

* `add-imm-sp-vs-zr`: register 31 is SP in ADD (immediate) and the zero register in ADD
  (shifted register). Four records: `add-imm-sp-vs-zr` (read as SP), `-dest` (written as
  SP), `-shifted` (read as the zero register) and `-shifted-dest` (written as the zero
  register).
* `w-zero-ext`: one record.
* `subs-carry-polarity`: two records, `subs-carry-polarity` and `-borrow`.
* `ldr-xzr-fault`: a load into the zero register still reads. Two records,
  `ldr-xzr-fault` and its control `ldr-xzr-readable`.
* `outcome-sep`: the four outcomes other than `retired`. Four records, `outcome-sep-fetch-fault`,
  `-data-fault`, `-trapped` and `-unsupported`; `outcomeSep_passes` is the one statement that
  all four pass, and `outcomeSep_distinct` says that the four steps give distinct outcomes.

Each record `t` has one theorem `t_passes : t.Passes`, the test. The other statements of a
record say that the test is what it says (`_decodes`, `_entry`, `_memory_wellFormed`,
`_fetch`, and for some the memory access), read the expected state back as plain values,
or exclude one wrong outcome.

## `w-zero-ext`: a 32-bit write clears bits 63:32

The rule: "When the data size is 32 bits, the lower 32 bits of the register are used and
the upper 32 bits are ignored on a read and cleared to zero on a write." (Arm ARM
DDI 0487 M.d, C1.2.6.1, p. C1-351.)

### The statements

* **The test is what it says.** `wZeroExt_decodes`: the word decodes to
  `ADD W0, W1, W2` with `LSL #0`. `wZeroExt_entry`: the initial PC is the address of the
  word. `wZeroExt_memory_wellFormed`: the memory of the test is
  well-formed, so the fetch cannot fail for a missing byte. `wZeroExt_fetch`: the word is
  fetched at `0x1000`.
* **The test passes.** `wZeroExt_passes`: one step from the initial state retires in
  `wZeroExtAfter`, with the memory unchanged.
* **The expected state, read back as plain values.** `wZeroExt_x0`: all 64 bits of X0 are
  `0x00000000_80000000`. `wZeroExt_x1`, `wZeroExt_x2`: X1 and X2 keep all 64 bits, the junk
  in their upper halves included. `wZeroExt_nzcv`: the flags are those before the step.
  `wZeroExt_pc`: the PC is `0x1004`.
* **The step is not one of the two wrong writes.** `wZeroExt_not_kept`: the outcome is not
  the state in which bits 63:32 of X0 are kept. `wZeroExt_not_signExtended`: it is not the
  state in which the 32-bit result is sign-extended.

`wZeroExtAfter` is written with a 64-bit write of a 64-bit literal, and the five read-backs
are checked by `decide` on that definition. So `wZeroExt_passes` compares what the model
computes through its 32-bit write with a value that does not go through that write.

### What is not claimed

One step of this model on one initial state. The two negative statements exclude two
particular wrong states and no others; that the outcome is exactly `wZeroExtAfter` is
`wZeroExt_passes`. Nothing here compares the model with hardware or with another model.

## `subs-carry-polarity` and `subs-carry-polarity-borrow`: C = 1 means no borrow

The rule: after SUBS (and CMP, its alias), the carry flag is 1 when the subtraction did not
borrow and 0 when it did. x86 sets its carry flag the other way round
(`Silmaril.Machine.AArch64.Litmus.Defs` names the source of this sentence). The A64 part of
the Arm ARM has no prose sentence for this. It follows from the Operation of SUBS (shifted
register) (Arm ARM C6.2.465; `subs_addsub_shift.xml:231-240`), which computes
`AddWithCarry{datasize}(operand1, NOT operand2, '1')`, and from `AddWithCarry`
(`shared_pseudocode.xml:41060-41070`). `addWithCarry_not_true_c` of
`Silmaril.Machine.AArch64.Flags.Thms` is the statement for all operands: C is set exactly
when the second operand is at most the first, as unsigned numbers.

The two tests are the same word, `subs w0, w1, w2`, on two initial states: `5 - 3`, which
does not borrow, and `3 - 5`, which does.

### The statements

For `subs-carry-polarity` (`subsCarryPolarity`), and with the same names after
`subsCarryPolarityBorrow_` for `subs-carry-polarity-borrow`:

* **The test is what it says.** `subsCarryPolarity_decodes`: the word decodes to
  `SUBS W0, W1, W2` with `LSL #0`. `subsCarryPolarity_entry`: the initial PC is the address
  of the word. `subsCarryPolarity_memory_wellFormed`: the memory of the test is
  well-formed. `subsCarryPolarity_fetch`: the word is fetched at `0x1000`.
* **The test passes.** `subsCarryPolarity_passes`: one step from the initial state retires
  in `subsCarryPolarityAfter`, with the memory unchanged.
* **The expected state, read back as plain values.** `subsCarryPolarity_x0`: all 64 bits of
  X0 are `0x00000000_00000002` (`0x00000000_FFFFFFFE` in the second test).
  `subsCarryPolarity_x1`, `subsCarryPolarity_x2`: X1 and X2 keep all 64 bits.
  `subsCarryPolarity_nzcv`: the flags are N=0 Z=0 C=1 V=0 (N=1 Z=0 C=0 V=0 in the second
  test). `subsCarryPolarity_pc`: the PC is `0x1004`.
* **The carry is not the borrow.** `subsCarryPolarity_not_x86`: the outcome is not the
  expected state with C replaced by the borrow, "W1 is below W2 as unsigned numbers", which
  is what the x86 polarity would give. In the first test the borrow is false and C is 1; in
  the second the borrow is true and C is 0. These two statements follow from the `_passes`
  theorems and add no evidence to them: they show what the wrong reading would give.

The expected states are written with a 64-bit write of a 64-bit literal and with four flag
literals, and the read-backs are checked by `decide` on those definitions. So the two
`_passes` theorems compare what the model computes through its 32-bit write and its
`addWithCarry` with values that go through neither. The values were worked out by hand
from `AddWithCarry`; the arithmetic is at `subsCarryPolarityAfter` and
`subsCarryPolarityBorrowAfter`.

### What is not claimed

One step of this model on each of two initial states. The two tests show the polarity on
`5 - 3` and `3 - 5` only; the statement for all operands is `addWithCarry_not_true_c`. Each
negative statement excludes one wrong state. Nothing here compares the model with hardware
or with another model, and nothing is stated about x86 beyond the sentence above.

## Register 31: `add-imm-sp-vs-zr`, `-dest`, `-shifted`, `-shifted-dest`

The rule: "In a general-purpose register field the value 31 represents either the current
stack pointer or the zero register, depending on the instruction and the operand
position." (Arm ARM C1.2.6.1, p. C1-351.) ADD (immediate) takes SP in both places
(`add_addsub_imm.xml:188-197`); ADD (shifted register) takes the zero register in both
(`add_addsub_shift.xml:213,219` with the `X{}` accessor, `shared_pseudocode.xml:20846-20868`).

### The statements

For each record (`addImmSpVsZr`, `addImmSpVsZrDest`, `addImmSpVsZrShifted`,
`addImmSpVsZrShiftedDest`):

* **The test is what it says.** `_decodes`, `_entry`, `_memory_wellFormed`, `_fetch`.
* **The test passes.** `_passes`: one step retires in the `…After` state, with the memory
  unchanged.
* **The expected state, read back as plain values.** `_x0`, `_sp`, `_nzcv`, `_pc` (those
  that the test is about): SP or X0 is `0x00010000_00000000` where it is written, `5` in
  `-shifted`, and SP is `0x0000FFFF_FFFFFFF0` where it is not written; the flags are those
  before the step.
* **Not the other reading of 31.** `addImmSpVsZr_not_zr` (X0 = `0x10`),
  `addImmSpVsZrDest_not_zr` (SP unchanged), `addImmSpVsZrShifted_not_sp`
  (X0 = `0x0000FFFF_FFFFFFF5`), `addImmSpVsZrShiftedDest_not_sp` (SP = `0x8000`).

## `ldr-xzr-fault` and `ldr-xzr-readable`: a load into the zero register still reads

The rule: LDR reads memory before it writes the register (`ldr_imm_gen.xml:395-396`), and
the read is checked against the read permission (`shared_pseudocode.xml:26560-26562`), so
`LDR XZR` faults when the bytes may not be read, although its value would be discarded.

### The statements

* **The tests are what they say.** `_decodes`, `_entry`, `_memory_wellFormed`, `_fetch`
  for both; `ldrXzrFault_load_none`: the load of the eight bytes fails;
  `ldrXzrReadable_load`: in the control it gives `0x88776655_44332211`.
* **The tests pass.** `ldrXzrFault_passes`: `dataFault`. `ldrXzrReadable_passes`: the
  control retires with only the PC changed.
* **Read back.** `ldrXzrReadable_sp` (SP is not the loaded value), `ldrXzrReadable_x0`,
  `ldrXzrReadable_pc`.
* **Not the wrong outcomes.** `ldrXzrFault_not_skipped`: not the retired state of a load
  that skipped the access. `ldrXzrReadable_not_sp`: not the state with the loaded value in
  SP.

## `outcome-sep-*`: the four outcomes other than `retired`

### The statements

* `outcome-sep-fetch-fault`: `_decodes` (two NOPs), `_memory_wellFormed`, `_fetch` at
  `0x1000`, `_misaligned` (bits [1:0] of the PC `0x1002` are `0b10`), `_fetchWord` (the
  four bytes at `0x1002` are mapped and executable, the word `0x201fd503`),
  `_decode_none` (that word does not decode), `_passes` (`fetchFault`). The PC is not the
  address of a word, so there is no `_entry`.
* `outcome-sep-data-fault`: `_decodes`, `_entry`, `_memory_wellFormed`, `_fetch`, `_load`
  (the bytes may be read), `_store_none` (they may not be written), `_passes`
  (`dataFault`).
* `outcome-sep-trapped`: `_decodes`, `_entry`, `_memory_wellFormed`, `_fetch`, `_passes`
  (`trapped 1000`).
* `outcome-sep-unsupported`: `_decodes` (`none`), `_entry`, `_memory_wellFormed`,
  `_fetch`, `_passes` (`unsupported 0x4ea28420`).
* `outcomeSep_passes` combines the four tests. `outcomeSep_distinct` shows that one step
  from each initial state gives four pairwise different outcomes.

## What is not claimed, for these tests

One step of this model on each initial state. Each negative statement excludes one wrong
outcome and follows from the `_passes` theorem of its test: the proof rewrites the step
with it and compares two values, so it adds no evidence to it. The pair of LDR tests shows
that the load faults with no permission and does not fault with read permission; it does
not show that the read permission alone decides, since a model that allowed a load from
bytes with any permission would pass both (`Silmaril.Machine.AArch64.Litmus.Defs` names the
statement that covers bytes that may be written and not read). `fetchFault` and
`dataFault` carry no state, so nothing is said about the registers or the memory after a
fault. `unsupported 0x4ea28420` is no claim about ADD (vector): in particular it is not a
claim that the instruction is undefined or that a program gets SIGILL; on an
implementation with FEAT_AdvSIMD, when EL0 access is enabled (as under Linux), it
executes. Nothing here compares the model with hardware or with another model.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

/-! ## `w-zero-ext`: the test is what it says -/

/-- The word `0x0b020020` decodes to ADD (shifted register), 32-bit, no flag write,
`Rd = 0`, `Rn = 1`, `Rm = 2`, `LSL #0`: `add w0, w1, w2` (Arm ARM C6.2.6). -/
theorem wZeroExt_decodes :
    wZeroExt.words.map decode = [some (.addSubShifted .w32 .add false 0 1 2 .lsl 0)] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem wZeroExt_entry : wZeroExt.core.pc = wZeroExt.base := by decide

/-- The memory of the test is well-formed for the mapping granularity 4: one region of four
bytes at `0x1000`, and each of them has a value. -/
theorem wZeroExt_memory_wellFormed : wZeroExt.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `20 00 02 0b` at `0x1000` are the word `0x0b020020`. -/
theorem wZeroExt_fetch : fetch wZeroExt.memory 0x1000#64 = some 0x0b020020#32 := by
  simp only [aarch64_image]
  decide

/-! ## `w-zero-ext`: the test passes -/

/-- **`w-zero-ext` passes.** One step from the initial state retires in `wZeroExtAfter`:
W1 + W2 = `0x7FFFFFFF + 1 = 0x80000000` is written to W0, which clears bits 63:32 of X0;
the flags, X1, X2 and the memory are unchanged; the PC is `0x1004`. -/
theorem wZeroExt_passes : wZeroExt.Passes := by
  change wZeroExt.initial.step = .retired ⟨wZeroExtAfter, wZeroExt.memory⟩
  rw [MState.step_of_fetch_decode wZeroExt_fetch (instr := .addSubShifted .w32 .add false
    0#5 1#5 2#5 .lsl 0#6) (by decide) (by decide) nofun]
  rfl

/-! ## `w-zero-ext`: the expected state, read back -/

/-- All 64 bits of X0 after the step: bit 31 is set and bits 63:32 are zero. -/
theorem wZeroExt_x0 : wZeroExtAfter.readX .w64 0#5 = 0x0000000080000000#64 := by decide

/-- X1 keeps all 64 bits: the instruction reads W1 and writes nothing to X1. -/
theorem wZeroExt_x1 : wZeroExtAfter.readX .w64 1#5 = 0xAAAAAAAA7FFFFFFF#64 := by decide

/-- X2 keeps all 64 bits: the instruction reads W2 and writes nothing to X2. -/
theorem wZeroExt_x2 : wZeroExtAfter.readX .w64 2#5 = 0xBBBBBBBB00000001#64 := by decide

/-- The flags are those before the step, N=1 Z=0 C=1 V=0: ADD does not write them
(`add_addsub_shift.xml:213-219`). -/
theorem wZeroExt_nzcv : wZeroExtAfter.nzcv = ⟨true, false, true, false⟩ := by decide

/-- The PC after the step is `0x1000 + 4`. -/
theorem wZeroExt_pc : wZeroExtAfter.pc = 0x1004#64 := by decide

/-! ## `w-zero-ext`: the step is not one of the two wrong writes -/

/-- Not the result of a write that keeps bits 63:32 (`0x12345678_80000000`). -/
theorem wZeroExt_not_kept :
    wZeroExt.initial.step ≠ .retired
      ⟨(wZeroExtBefore.writeX .w64 0#5 0x1234567880000000#64).setPC 0x1004#64,
        wZeroExt.memory⟩ := by
  rw [show wZeroExt.initial.step = _ from wZeroExt_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.readX .w64 0#5)
    (Outcome.retired.inj same)) (by decide)

/-- Not the result of a write that sign-extends (`0xFFFFFFFF_80000000`). -/
theorem wZeroExt_not_signExtended :
    wZeroExt.initial.step ≠ .retired
      ⟨(wZeroExtBefore.writeX .w64 0#5 0xFFFFFFFF80000000#64).setPC 0x1004#64,
        wZeroExt.memory⟩ := by
  rw [show wZeroExt.initial.step = _ from wZeroExt_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.readX .w64 0#5)
    (Outcome.retired.inj same)) (by decide)

/-! ## `subs-carry-polarity` -/

/-- The word `0x6b020020` decodes to SUBS (shifted register), 32-bit, with flag write,
`Rd = 0`, `Rn = 1`, `Rm = 2`, `LSL #0`: `subs w0, w1, w2` (Arm ARM C6.2.465). -/
theorem subsCarryPolarity_decodes :
    subsCarryPolarity.words.map decode =
      [some (.addSubShifted .w32 .sub true 0 1 2 .lsl 0)] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem subsCarryPolarity_entry : subsCarryPolarity.core.pc = subsCarryPolarity.base := by
  decide

/-- The memory of the test is well-formed for the mapping granularity 4: one region of four
bytes at `0x1000`, and each of them has a value. -/
theorem subsCarryPolarity_memory_wellFormed : subsCarryPolarity.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `20 00 02 6b` at `0x1000` are the word `0x6b020020`. -/
theorem subsCarryPolarity_fetch :
    fetch subsCarryPolarity.memory 0x1000#64 = some 0x6b020020#32 := by
  simp only [aarch64_image]
  decide

/-- **`subs-carry-polarity` passes.** One step from the initial state retires in
`subsCarryPolarityAfter`: W1 - W2 = `5 - 3 = 2` is written to W0, which clears bits 63:32
of X0; the flags are N=0 Z=0 C=1 V=0; X1, X2 and the memory are unchanged; the PC is
`0x1004`. The subtraction does not borrow, and C is 1. -/
theorem subsCarryPolarity_passes : subsCarryPolarity.Passes := by
  rw [Litmus.Passes, MState.step_of_fetch_decode subsCarryPolarity_fetch (instr :=
    .addSubShifted .w32 .sub true 0#5 1#5 2#5 .lsl 0#6) (by decide) (by decide) nofun]
  rfl

/-- All 64 bits of X0 after the step: the 32-bit result `2`, and bits 63:32 zero. -/
theorem subsCarryPolarity_x0 :
    subsCarryPolarityAfter.readX .w64 0#5 = 0x0000000000000002#64 := by
  decide

/-- X1 keeps all 64 bits: the instruction reads W1 and writes nothing to X1. -/
theorem subsCarryPolarity_x1 :
    subsCarryPolarityAfter.readX .w64 1#5 = 0xAAAAAAAA00000005#64 := by
  decide

/-- X2 keeps all 64 bits: the instruction reads W2 and writes nothing to X2. -/
theorem subsCarryPolarity_x2 :
    subsCarryPolarityAfter.readX .w64 2#5 = 0xBBBBBBBB00000003#64 := by
  decide

/-- The flags after the step are N=0 Z=0 C=1 V=0: all four differ from the flags before. -/
theorem subsCarryPolarity_nzcv :
    subsCarryPolarityAfter.nzcv = ⟨false, false, true, false⟩ := by
  decide

/-- The PC after the step is `0x1000 + 4`. -/
theorem subsCarryPolarity_pc : subsCarryPolarityAfter.pc = 0x1004#64 := by decide

/-- **The carry is not the borrow.** The outcome is not `subsCarryPolarityAfter` with C
replaced by the borrow, "W1 is below W2 as unsigned numbers". Here `5 < 3` is false, so
that state has C = 0, and the step gives C = 1. With the x86 polarity, where the carry flag
after a subtraction is the borrow, the step would give that state and this statement would
be false.

This statement follows from `subsCarryPolarity_passes`: the proof rewrites the step with it
and then compares two flag values. So it would hold with any other wrong flag in that
place, and it adds no evidence to `subsCarryPolarity_passes`. It is here to show a reader
what the wrong reading would give. -/
theorem subsCarryPolarity_not_x86 :
    subsCarryPolarity.initial.step ≠ .retired
      ⟨subsCarryPolarityAfter.setNZCV ⟨false, false,
          decide ((subsCarryPolarityBefore.readX .w32 1#5).toNat <
            (subsCarryPolarityBefore.readX .w32 2#5).toNat), false⟩,
        subsCarryPolarity.memory⟩ := by
  rw [show subsCarryPolarity.initial.step = _ from subsCarryPolarity_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.nzcv.c)
    (Outcome.retired.inj same)) (by decide)

/-! ## `subs-carry-polarity-borrow` -/

/-- The word `0x6b020020` decodes to SUBS (shifted register), 32-bit, with flag write,
`Rd = 0`, `Rn = 1`, `Rm = 2`, `LSL #0`: `subs w0, w1, w2` (Arm ARM C6.2.465). -/
theorem subsCarryPolarityBorrow_decodes :
    subsCarryPolarityBorrow.words.map decode =
      [some (.addSubShifted .w32 .sub true 0 1 2 .lsl 0)] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem subsCarryPolarityBorrow_entry :
    subsCarryPolarityBorrow.core.pc = subsCarryPolarityBorrow.base := by
  decide

/-- The memory of the test is well-formed for the mapping granularity 4: one region of four
bytes at `0x1000`, and each of them has a value. -/
theorem subsCarryPolarityBorrow_memory_wellFormed :
    subsCarryPolarityBorrow.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `20 00 02 6b` at `0x1000` are the word `0x6b020020`. -/
theorem subsCarryPolarityBorrow_fetch :
    fetch subsCarryPolarityBorrow.memory 0x1000#64 = some 0x6b020020#32 := by
  simp only [aarch64_image]
  decide

/-- **`subs-carry-polarity-borrow` passes.** One step from the initial state retires in
`subsCarryPolarityBorrowAfter`: W1 - W2 = `3 - 5 = 0xFFFFFFFE` is written to W0, which
clears bits 63:32 of X0; the flags are N=1 Z=0 C=0 V=0; X1, X2 and the memory are
unchanged; the PC is `0x1004`. The subtraction borrows, and C is 0. -/
theorem subsCarryPolarityBorrow_passes : subsCarryPolarityBorrow.Passes := by
  rw [Litmus.Passes, MState.step_of_fetch_decode subsCarryPolarityBorrow_fetch (instr :=
    .addSubShifted .w32 .sub true 0#5 1#5 2#5 .lsl 0#6) (by decide) (by decide) nofun]
  rfl

/-- All 64 bits of X0 after the step: the 32-bit result `0xFFFFFFFE`, and bits 63:32 zero.
The result has bit 31 set, and it is not sign-extended. -/
theorem subsCarryPolarityBorrow_x0 :
    subsCarryPolarityBorrowAfter.readX .w64 0#5 = 0x00000000FFFFFFFE#64 := by
  decide

/-- X1 keeps all 64 bits: the instruction reads W1 and writes nothing to X1. -/
theorem subsCarryPolarityBorrow_x1 :
    subsCarryPolarityBorrowAfter.readX .w64 1#5 = 0xAAAAAAAA00000003#64 := by
  decide

/-- X2 keeps all 64 bits: the instruction reads W2 and writes nothing to X2. -/
theorem subsCarryPolarityBorrow_x2 :
    subsCarryPolarityBorrowAfter.readX .w64 2#5 = 0xBBBBBBBB00000005#64 := by
  decide

/-- The flags after the step are N=1 Z=0 C=0 V=0: all four differ from the flags before. -/
theorem subsCarryPolarityBorrow_nzcv :
    subsCarryPolarityBorrowAfter.nzcv = ⟨true, false, false, false⟩ := by
  decide

/-- The PC after the step is `0x1000 + 4`. -/
theorem subsCarryPolarityBorrow_pc : subsCarryPolarityBorrowAfter.pc = 0x1004#64 := by decide

/-- **The carry is not the borrow.** The outcome is not `subsCarryPolarityBorrowAfter`
with C replaced by the borrow, "W1 is below W2 as unsigned numbers". Here `3 < 5` is true,
so that state has C = 1, and the step gives C = 0. With the x86 polarity the step would
give that state and this statement would be false.

This statement follows from `subsCarryPolarityBorrow_passes`: the proof rewrites the step
with it and then compares two flag values. So it would hold with any other wrong flag in
that place, and it adds no evidence to `subsCarryPolarityBorrow_passes`. It is here to show
a reader what the wrong reading would give. -/
theorem subsCarryPolarityBorrow_not_x86 :
    subsCarryPolarityBorrow.initial.step ≠ .retired
      ⟨subsCarryPolarityBorrowAfter.setNZCV ⟨true, false,
          decide ((subsCarryPolarityBorrowBefore.readX .w32 1#5).toNat <
            (subsCarryPolarityBorrowBefore.readX .w32 2#5).toNat), false⟩,
        subsCarryPolarityBorrow.memory⟩ := by
  rw [show subsCarryPolarityBorrow.initial.step = _ from subsCarryPolarityBorrow_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.nzcv.c)
    (Outcome.retired.inj same)) (by decide)

/-! ## `add-imm-sp-vs-zr`: register 31 read as SP -/

/-- The word `0x910043e0` decodes to ADD (immediate), 64-bit, `Rd = 0`, `Rn = 31`,
`imm12 = 16`, no shift: `add x0, sp, #0x10` (Arm ARM C6.2.5). -/
theorem addImmSpVsZr_decodes :
    addImmSpVsZr.words.map decode = [some (.addSubImm .w64 .add 0 31 16 false)] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem addImmSpVsZr_entry : addImmSpVsZr.core.pc = addImmSpVsZr.base := by decide

/-- The memory of the test is well-formed for the mapping granularity 4: one region of four
bytes at `0x1000`, and each of them has a value. -/
theorem addImmSpVsZr_memory_wellFormed : addImmSpVsZr.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `e0 43 00 91` at `0x1000` are the word `0x910043e0`. -/
theorem addImmSpVsZr_fetch : fetch addImmSpVsZr.memory 0x1000#64 = some 0x910043e0#32 := by
  simp only [aarch64_image]
  decide

/-- **`add-imm-sp-vs-zr` passes.** One step from the initial state retires in
`addImmSpVsZrAfter`: register 31 in the first source operand of ADD (immediate) is SP
(`add_addsub_imm.xml:188`), so X0 = `0x0000FFFFFFFFFFF0 + 0x10 = 0x0001000000000000`; SP,
the flags and the memory are unchanged; the PC is `0x1004`. -/
theorem addImmSpVsZr_passes : addImmSpVsZr.Passes := by
  rw [Litmus.Passes, MState.step_of_fetch_decode addImmSpVsZr_fetch
    (instr := .addSubImm .w64 .add 0#5 31#5 16#12 false) (by decide) (by decide) nofun]
  rfl

/-- All 64 bits of X0 after the step: SP + 16, with the carry into bit 48. -/
theorem addImmSpVsZr_x0 : addImmSpVsZrAfter.readX .w64 0#5 = 0x0001000000000000#64 := by
  decide

/-- SP after the step is SP before it: the instruction reads SP and does not write it. -/
theorem addImmSpVsZr_sp : addImmSpVsZrAfter.sp = 0x0000FFFFFFFFFFF0#64 := by decide

/-- The flags are those before the step, N=1 Z=0 C=1 V=0: ADD does not write them. -/
theorem addImmSpVsZr_nzcv : addImmSpVsZrAfter.nzcv = ⟨true, false, true, false⟩ := by decide

/-- The PC after the step is `0x1000 + 4`. -/
theorem addImmSpVsZr_pc : addImmSpVsZrAfter.pc = 0x1004#64 := by decide

/-- Not the result of reading register 31 as the zero register: X0 = `0 + 16 = 0x10`. This
follows from `addImmSpVsZr_passes` and adds no evidence to it. -/
theorem addImmSpVsZr_not_zr :
    addImmSpVsZr.initial.step ≠ .retired
      ⟨(addImmSpVsZrBefore.writeX .w64 0 0x10#64).setPC 0x1004#64, addImmSpVsZr.memory⟩ := by
  rw [show addImmSpVsZr.initial.step = _ from addImmSpVsZr_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.readX .w64 0#5)
    (Outcome.retired.inj same)) (by decide)

/-! ## `add-imm-sp-vs-zr-dest`: register 31 written as SP -/

/-- The word `0x9100401f` decodes to ADD (immediate), 64-bit, `Rd = 31`, `Rn = 0`,
`imm12 = 16`, no shift: `add sp, x0, #0x10` (Arm ARM C6.2.5). -/
theorem addImmSpVsZrDest_decodes :
    addImmSpVsZrDest.words.map decode = [some (.addSubImm .w64 .add 31 0 16 false)] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem addImmSpVsZrDest_entry : addImmSpVsZrDest.core.pc = addImmSpVsZrDest.base := by
  decide

/-- The memory of the test is well-formed for the mapping granularity 4. -/
theorem addImmSpVsZrDest_memory_wellFormed : addImmSpVsZrDest.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `1f 40 00 91` at `0x1000` are the word `0x9100401f`. -/
theorem addImmSpVsZrDest_fetch :
    fetch addImmSpVsZrDest.memory 0x1000#64 = some 0x9100401f#32 := by
  simp only [aarch64_image]
  decide

/-- **`add-imm-sp-vs-zr-dest` passes.** One step from the initial state retires in
`addImmSpVsZrDestAfter`: register 31 as the destination of ADD (immediate) is SP
(`add_addsub_imm.xml:194-195`), so SP = `0x0000FFFFFFFFFFF0 + 0x10 = 0x0001000000000000`;
X0, the flags and the memory are unchanged; the PC is `0x1004`. -/
theorem addImmSpVsZrDest_passes : addImmSpVsZrDest.Passes := by
  rw [Litmus.Passes, MState.step_of_fetch_decode addImmSpVsZrDest_fetch
    (instr := .addSubImm .w64 .add 31#5 0#5 16#12 false) (by decide) (by decide) nofun]
  rfl

/-- All 64 bits of SP after the step: X0 + 16. -/
theorem addImmSpVsZrDest_sp : addImmSpVsZrDestAfter.sp = 0x0001000000000000#64 := by decide

/-- X0 keeps all 64 bits: the instruction reads X0 and does not write it. -/
theorem addImmSpVsZrDest_x0 : addImmSpVsZrDestAfter.readX .w64 0#5 = 0x0000FFFFFFFFFFF0#64 := by
  decide

/-- The flags are those before the step, N=1 Z=0 C=1 V=0. -/
theorem addImmSpVsZrDest_nzcv : addImmSpVsZrDestAfter.nzcv = ⟨true, false, true, false⟩ := by
  decide

/-- The PC after the step is `0x1000 + 4`. -/
theorem addImmSpVsZrDest_pc : addImmSpVsZrDestAfter.pc = 0x1004#64 := by decide

/-- Not the result of a write to register 31 that is discarded, as for the zero register:
SP would stay `0x7FF0`. This follows from `addImmSpVsZrDest_passes`. -/
theorem addImmSpVsZrDest_not_zr :
    addImmSpVsZrDest.initial.step ≠ .retired
      ⟨addImmSpVsZrDestBefore.setPC 0x1004#64, addImmSpVsZrDest.memory⟩ := by
  rw [show addImmSpVsZrDest.initial.step = _ from addImmSpVsZrDest_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.sp)
    (Outcome.retired.inj same)) (by decide)

/-! ## `add-imm-sp-vs-zr-shifted`: register 31 read as the zero register -/

/-- The word `0x8b0103e0` decodes to ADD (shifted register), 64-bit, no flag write,
`Rd = 0`, `Rn = 31`, `Rm = 1`, `LSL #0`: `add x0, xzr, x1` (Arm ARM C6.2.6). -/
theorem addImmSpVsZrShifted_decodes :
    addImmSpVsZrShifted.words.map decode =
      [some (.addSubShifted .w64 .add false 0 31 1 .lsl 0)] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem addImmSpVsZrShifted_entry : addImmSpVsZrShifted.core.pc = addImmSpVsZrShifted.base := by
  decide

/-- The memory of the test is well-formed for the mapping granularity 4. -/
theorem addImmSpVsZrShifted_memory_wellFormed : addImmSpVsZrShifted.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `e0 03 01 8b` at `0x1000` are the word `0x8b0103e0`. -/
theorem addImmSpVsZrShifted_fetch :
    fetch addImmSpVsZrShifted.memory 0x1000#64 = some 0x8b0103e0#32 := by
  simp only [aarch64_image]
  decide

/-- **`add-imm-sp-vs-zr-shifted` passes.** One step from the initial state retires in
`addImmSpVsZrShiftedAfter`: register 31 in the first source operand of ADD (shifted
register) is the zero register (`add_addsub_shift.xml:213`), so X0 = `0 + 5 = 5`; SP, X1,
the flags and the memory are unchanged; the PC is `0x1004`. -/
theorem addImmSpVsZrShifted_passes : addImmSpVsZrShifted.Passes := by
  rw [Litmus.Passes, MState.step_of_fetch_decode addImmSpVsZrShifted_fetch (instr :=
    .addSubShifted .w64 .add false 0#5 31#5 1#5 .lsl 0#6) (by decide) (by decide) nofun]
  rfl

/-- All 64 bits of X0 after the step: `0 + 5`. -/
theorem addImmSpVsZrShifted_x0 :
    addImmSpVsZrShiftedAfter.readX .w64 0#5 = 0x0000000000000005#64 := by
  decide

/-- SP after the step is SP before it. -/
theorem addImmSpVsZrShifted_sp : addImmSpVsZrShiftedAfter.sp = 0x0000FFFFFFFFFFF0#64 := by
  decide

/-- The flags are those before the step, N=1 Z=0 C=1 V=0. -/
theorem addImmSpVsZrShifted_nzcv :
    addImmSpVsZrShiftedAfter.nzcv = ⟨true, false, true, false⟩ := by
  decide

/-- The PC after the step is `0x1000 + 4`. -/
theorem addImmSpVsZrShifted_pc : addImmSpVsZrShiftedAfter.pc = 0x1004#64 := by decide

/-- Not the result of reading register 31 as SP: X0 = `0x0000FFFFFFFFFFF0 + 5`. This follows
from `addImmSpVsZrShifted_passes`. -/
theorem addImmSpVsZrShifted_not_sp :
    addImmSpVsZrShifted.initial.step ≠ .retired
      ⟨(addImmSpVsZrShiftedBefore.writeX .w64 0 0x0000FFFFFFFFFFF5#64).setPC 0x1004#64,
        addImmSpVsZrShifted.memory⟩ := by
  rw [show addImmSpVsZrShifted.initial.step = _ from addImmSpVsZrShifted_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.readX .w64 0#5)
    (Outcome.retired.inj same)) (by decide)

/-! ## `add-imm-sp-vs-zr-shifted-dest`: register 31 written as the zero register -/

/-- The word `0x8b01001f` decodes to ADD (shifted register), 64-bit, no flag write,
`Rd = 31`, `Rn = 0`, `Rm = 1`, `LSL #0`: `add xzr, x0, x1` (Arm ARM C6.2.6). -/
theorem addImmSpVsZrShiftedDest_decodes :
    addImmSpVsZrShiftedDest.words.map decode =
      [some (.addSubShifted .w64 .add false 31 0 1 .lsl 0)] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem addImmSpVsZrShiftedDest_entry :
    addImmSpVsZrShiftedDest.core.pc = addImmSpVsZrShiftedDest.base := by
  decide

/-- The memory of the test is well-formed for the mapping granularity 4. -/
theorem addImmSpVsZrShiftedDest_memory_wellFormed :
    addImmSpVsZrShiftedDest.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `1f 00 01 8b` at `0x1000` are the word `0x8b01001f`. -/
theorem addImmSpVsZrShiftedDest_fetch :
    fetch addImmSpVsZrShiftedDest.memory 0x1000#64 = some 0x8b01001f#32 := by
  simp only [aarch64_image]
  decide

/-- **`add-imm-sp-vs-zr-shifted-dest` passes.** One step from the initial state retires in
`addImmSpVsZrShiftedDestAfter`: register 31 as the destination of ADD (shifted register)
is the zero register (`add_addsub_shift.xml:219`), so the sum `0x8000` is discarded; SP,
X0, X1, the flags and the memory are unchanged; the PC is `0x1004`. -/
theorem addImmSpVsZrShiftedDest_passes : addImmSpVsZrShiftedDest.Passes := by
  rw [Litmus.Passes, MState.step_of_fetch_decode addImmSpVsZrShiftedDest_fetch (instr :=
    .addSubShifted .w64 .add false 31#5 0#5 1#5 .lsl 0#6) (by decide) (by decide) nofun]
  rfl

/-- SP after the step is SP before it. -/
theorem addImmSpVsZrShiftedDest_sp :
    addImmSpVsZrShiftedDestAfter.sp = 0x0000FFFFFFFFFFF0#64 := by
  decide

/-- The PC after the step is `0x1000 + 4`. -/
theorem addImmSpVsZrShiftedDest_pc : addImmSpVsZrShiftedDestAfter.pc = 0x1004#64 := by decide

/-- Not the result of writing register 31 as SP: SP = `0x7FF0 + 0x10 = 0x8000`. This follows
from `addImmSpVsZrShiftedDest_passes`. -/
theorem addImmSpVsZrShiftedDest_not_sp :
    addImmSpVsZrShiftedDest.initial.step ≠ .retired
      ⟨{ addImmSpVsZrShiftedDestBefore.setPC 0x1004#64 with sp := 0x8000#64 },
        addImmSpVsZrShiftedDest.memory⟩ := by
  rw [show addImmSpVsZrShiftedDest.initial.step = _ from addImmSpVsZrShiftedDest_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.sp)
    (Outcome.retired.inj same)) (by decide)

/-! ## `ldr-xzr-fault`: a load into the zero register still reads -/

/-- The word `0xf940001f` decodes to LDR (immediate), 64-bit, unsigned offset `0`,
`Rt = 31`, `Rn = 0`: `ldr xzr, [x0]` (Arm ARM C6.2.216). -/
theorem ldrXzrFault_decodes :
    ldrXzrFault.words.map decode =
      [some (.loadStoreImm (.ldr .w64) 31 0 (.unsignedOffset 0))] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem ldrXzrFault_entry : ldrXzrFault.core.pc = ldrXzrFault.base := by decide

/-- The memory of the test is well-formed for the mapping granularity 4: the four bytes of
the code and the eight data bytes each have a value. -/
theorem ldrXzrFault_memory_wellFormed : ldrXzrFault.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `1f 00 40 f9` at `0x1000` are the word `0xf940001f`. -/
theorem ldrXzrFault_fetch : fetch ldrXzrFault.memory 0x1000#64 = some 0xf940001f#32 := by
  simp only [aarch64_image]
  decide

/-- The load of the eight bytes at `0x2000` fails. In this test they lie in a region with no
permission (`ldrXzrFault.data`); this statement alone does not say why the load fails. -/
theorem ldrXzrFault_load_none : load ldrXzrFault.memory 0x2000#64 8 = none := by
  simp only [aarch64_image]
  decide

/-- **`ldr-xzr-fault` passes.** One step from the initial state gives `dataFault`: the load
reads before it writes the register (`ldr_imm_gen.xml:395-396`), and the bytes may not be
read (`shared_pseudocode.xml:26560-26562`). That the value would be discarded makes no
difference. -/
theorem ldrXzrFault_passes : ldrXzrFault.Passes := by
  rw [Litmus.Passes, MState.step_of_fetch_decode ldrXzrFault_fetch (instr :=
    .loadStoreImm (.ldr .w64) 31#5 0#5 (.unsignedOffset 0#12)) (by decide) (by decide) nofun]
  exact Instr.exec_ldr_offset_of_fault _ ldrXzrFault_load_none

/-- Not the result of skipping the access because the value is discarded: that would retire
with only the PC changed. This follows from `ldrXzrFault_passes`. -/
theorem ldrXzrFault_not_skipped :
    ldrXzrFault.initial.step ≠ .retired
      ⟨ldrXzrFaultBefore.setPC 0x1004#64, ldrXzrFault.memory⟩ := by
  rw [show ldrXzrFault.initial.step = .dataFault from ldrXzrFault_passes]
  nofun

/-! ## `ldr-xzr-readable`: the control -/

/-- The word `0xf940001f` decodes to `ldr xzr, [x0]`, as in `ldr-xzr-fault`. -/
theorem ldrXzrReadable_decodes :
    ldrXzrReadable.words.map decode =
      [some (.loadStoreImm (.ldr .w64) 31 0 (.unsignedOffset 0))] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem ldrXzrReadable_entry : ldrXzrReadable.core.pc = ldrXzrReadable.base := by decide

/-- The memory of the test is well-formed for the mapping granularity 4. -/
theorem ldrXzrReadable_memory_wellFormed : ldrXzrReadable.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `1f 00 40 f9` at `0x1000` are the word `0xf940001f`. -/
theorem ldrXzrReadable_fetch :
    fetch ldrXzrReadable.memory 0x1000#64 = some 0xf940001f#32 := by
  simp only [aarch64_image]
  decide

/-- The eight bytes at `0x2000` load, least significant first, as `0x8877665544332211`. -/
theorem ldrXzrReadable_load :
    load ldrXzrReadable.memory 0x2000#64 8 = some 0x8877665544332211#64 := by
  simp only [aarch64_image]
  decide

/-- **`ldr-xzr-readable` passes.** One step from the initial state retires in
`ldrXzrReadableAfter`: the bytes load, and the write of the value to register 31 is
discarded (`shared_pseudocode.xml:20852-20854`); X0, SP, the flags and the memory are
unchanged; the PC is `0x1004`. -/
theorem ldrXzrReadable_passes : ldrXzrReadable.Passes := by
  rw [Litmus.Passes, MState.step_of_fetch_decode ldrXzrReadable_fetch (instr :=
    .loadStoreImm (.ldr .w64) 31#5 0#5 (.unsignedOffset 0#12)) (by decide) (by decide) nofun]
  exact Eq.trans (Instr.exec_ldr_offset_of_load _ ldrXzrReadable_load) rfl

/-- SP after the step is SP before it, not the loaded value. -/
theorem ldrXzrReadable_sp : ldrXzrReadableAfter.sp = 0x0000FFFFFFFFFFF0#64 := by decide

/-- X0, the base register, is unchanged. -/
theorem ldrXzrReadable_x0 : ldrXzrReadableAfter.readX .w64 0#5 = 0x0000000000002000#64 := by
  decide

/-- The PC after the step is `0x1000 + 4`. -/
theorem ldrXzrReadable_pc : ldrXzrReadableAfter.pc = 0x1004#64 := by decide

/-- Not the result of taking register 31 for SP: SP = `0x8877665544332211`. This follows from
`ldrXzrReadable_passes`. -/
theorem ldrXzrReadable_not_sp :
    ldrXzrReadable.initial.step ≠ .retired
      ⟨{ ldrXzrFaultBefore.setPC 0x1004#64 with sp := 0x8877665544332211#64 },
        ldrXzrReadable.memory⟩ := by
  rw [show ldrXzrReadable.initial.step = _ from ldrXzrReadable_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.sp)
    (Outcome.retired.inj same)) (by decide)

/-! ## `outcome-sep-fetch-fault`: a misaligned PC -/

/-- The two words `0xd503201f` decode to NOP (Arm ARM C6.2.299). -/
theorem outcomeSepFetchFault_decodes :
    outcomeSepFetchFault.words.map decode = [some .nop, some .nop] := by
  decide

/-- The memory of the test is well-formed for the mapping granularity 4: one region of eight
bytes at `0x1000`, and each of them has a value. -/
theorem outcomeSepFetchFault_memory_wellFormed : outcomeSepFetchFault.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `1f 20 03 d5` at `0x1000` are the word `0xd503201f`. -/
theorem outcomeSepFetchFault_fetch :
    fetch outcomeSepFetchFault.memory 0x1000#64 = some 0xd503201f#32 := by
  simp only [aarch64_image]
  decide

/-- Bits [1:0] of the initial PC `0x1002` are not `0b00`. -/
theorem outcomeSepFetchFault_misaligned :
    outcomeSepFetchFault.core.pc.extractLsb' 0 2 ≠ 0b00#2 := by
  decide

/-- The four bytes at the misaligned PC are mapped and executable: `03 d5 1f 20`, the word
`0x201fd503`. So the fetch fails for the alignment alone. -/
theorem outcomeSepFetchFault_fetchWord :
    fetchWord outcomeSepFetchFault.memory 0x1002#64 = some 0x201fd503#32 := by
  simp only [aarch64_image]
  decide

/-- The word at the misaligned PC does not decode. A model without the alignment check would
give `unsupported 0x201fd503`, not `fetchFault`. -/
theorem outcomeSepFetchFault_decode_none : decode 0x201fd503#32 = none := by decide

/-- **`outcome-sep-fetch-fault` passes.** One step from the initial state gives
`fetchFault`: the PC is misaligned (R_QCCWG, R_SJLDM, Arm ARM D1.4.10.1, p. D1-7258). -/
theorem outcomeSepFetchFault_passes : outcomeSepFetchFault.Passes :=
  MState.step_fetchFault_of_misaligned (by decide)

/-! ## `outcome-sep-data-fault`: a store to bytes that may not be written -/

/-- The word `0xf9000001` decodes to STR (immediate), 64-bit, unsigned offset `0`, `Rt = 1`,
`Rn = 0`: `str x1, [x0]` (Arm ARM C6.2.415). -/
theorem outcomeSepDataFault_decodes :
    outcomeSepDataFault.words.map decode =
      [some (.loadStoreImm (.str .w64) 1 0 (.unsignedOffset 0))] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem outcomeSepDataFault_entry : outcomeSepDataFault.core.pc = outcomeSepDataFault.base := by
  decide

/-- The memory of the test is well-formed for the mapping granularity 4. -/
theorem outcomeSepDataFault_memory_wellFormed : outcomeSepDataFault.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `01 00 00 f9` at `0x1000` are the word `0xf9000001`. -/
theorem outcomeSepDataFault_fetch :
    fetch outcomeSepDataFault.memory 0x1000#64 = some 0xf9000001#32 := by
  simp only [aarch64_image]
  decide

/-- The eight bytes at `0x2000` are mapped and may be read: they load as
`0xAAAAAAAAAAAAAAAA`. So the fault below comes from the write permission. -/
theorem outcomeSepDataFault_load :
    load outcomeSepDataFault.memory 0x2000#64 8 = some 0xAAAAAAAAAAAAAAAA#64 := by
  simp only [aarch64_image]
  decide

/-- The store of X1 to the eight bytes at `0x2000` fails: they may not be written. -/
theorem outcomeSepDataFault_store_none :
    store outcomeSepDataFault.memory 0x2000#64 8 0x1122334455667788#64 = none := by
  simp only [aarch64_image]
  decide

/-- **`outcome-sep-data-fault` passes.** One step from the initial state gives `dataFault`:
the store is checked against the write permission (`shared_pseudocode.xml:26563-26565`),
and the bytes may not be written. -/
theorem outcomeSepDataFault_passes : outcomeSepDataFault.Passes := by
  rw [Litmus.Passes, MState.step_of_fetch_decode outcomeSepDataFault_fetch (instr :=
    .loadStoreImm (.str .w64) 1#5 0#5 (.unsignedOffset 0#12)) (by decide) (by decide) nofun]
  exact Instr.exec_str_offset_of_fault _ outcomeSepDataFault_store_none

/-! ## `outcome-sep-trapped`: BRK -/

/-- The word `0xd4207d00` decodes to BRK with the immediate `1000`: `brk #0x3e8` (Arm ARM
C6.2.49). -/
theorem outcomeSepTrapped_decodes : outcomeSepTrapped.words.map decode = [some (.brk 1000)] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem outcomeSepTrapped_entry : outcomeSepTrapped.core.pc = outcomeSepTrapped.base := by
  decide

/-- The memory of the test is well-formed for the mapping granularity 4. -/
theorem outcomeSepTrapped_memory_wellFormed : outcomeSepTrapped.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `00 7d 20 d4` at `0x1000` are the word `0xd4207d00`. -/
theorem outcomeSepTrapped_fetch :
    fetch outcomeSepTrapped.memory 0x1000#64 = some 0xd4207d00#32 := by
  simp only [aarch64_image]
  decide

/-- **`outcome-sep-trapped` passes.** One step from the initial state gives `trapped 1000`:
BRK raises a Breakpoint Instruction exception with its immediate (`brk.xml:76,95`), which
the exception records in `ISS[15:0]` (Arm ARM D2.7.3.1, Table D2-7, p. D2-7295). -/
theorem outcomeSepTrapped_passes : outcomeSepTrapped.Passes := by
  rw [Litmus.Passes, MState.step_of_fetch_decode outcomeSepTrapped_fetch
    (instr := .brk 1000#16) (by decide) (by decide) nofun]
  rfl

/-! ## `outcome-sep-unsupported`: an instruction the model does not cover -/

/-- The word `0x4ea28420`, ADD (vector) `add v0.4s, v1.4s, v2.4s` (Arm ARM C7.2.2), does not
decode in this model: it leaves Advanced SIMD out. -/
theorem outcomeSepUnsupported_decodes : outcomeSepUnsupported.words.map decode = [none] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem outcomeSepUnsupported_entry :
    outcomeSepUnsupported.core.pc = outcomeSepUnsupported.base := by
  decide

/-- The memory of the test is well-formed for the mapping granularity 4. -/
theorem outcomeSepUnsupported_memory_wellFormed : outcomeSepUnsupported.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `20 84 a2 4e` at `0x1000` are the word `0x4ea28420`. -/
theorem outcomeSepUnsupported_fetch :
    fetch outcomeSepUnsupported.memory 0x1000#64 = some 0x4ea28420#32 := by
  simp only [aarch64_image]
  decide

/-- **`outcome-sep-unsupported` passes.** One step from the initial state gives
`unsupported 0x4ea28420`: the model makes no claim about this word. That is not a claim
that hardware raises an Undefined Instruction exception, or that a program gets SIGILL: on
an implementation with FEAT_AdvSIMD, when EL0 access is enabled (as under Linux), the
instruction executes. -/
theorem outcomeSepUnsupported_passes : outcomeSepUnsupported.Passes :=
  MState.step_unsupported_of_decode_none outcomeSepUnsupported_fetch (by decide)

/-! ## `outcome-sep`: the four tests together -/

/-- **`outcome-sep` passes**: all four tests `outcome-sep-*` pass. -/
theorem outcomeSep_passes :
    outcomeSepFetchFault.Passes ∧ outcomeSepDataFault.Passes ∧ outcomeSepTrapped.Passes ∧
      outcomeSepUnsupported.Passes :=
  ⟨outcomeSepFetchFault_passes, outcomeSepDataFault_passes, outcomeSepTrapped_passes,
    outcomeSepUnsupported_passes⟩

/-- The four steps in `outcome-sep-*` give pairwise different outcomes. -/
theorem outcomeSep_distinct :
    [outcomeSepFetchFault.initial.step, outcomeSepDataFault.initial.step,
      outcomeSepTrapped.initial.step, outcomeSepUnsupported.initial.step].Pairwise
      (· ≠ ·) := by
  rw [outcomeSepFetchFault_passes, outcomeSepDataFault_passes, outcomeSepTrapped_passes,
    outcomeSepUnsupported_passes]
  simp [outcomeSepFetchFault, outcomeSepDataFault, outcomeSepTrapped, outcomeSepUnsupported]

end Silmaril.Machine.AArch64
