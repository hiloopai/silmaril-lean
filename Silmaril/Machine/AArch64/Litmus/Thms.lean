module

public import Silmaril.Machine.AArch64.Litmus.Defs
public import Silmaril.Machine.AArch64.Step.Thms
public import Silmaril.Machine.AArch64.Decode.Thms
public import Silmaril.Machine.AArch64.State.Thms

/-!
# AArch64 litmus test `w-zero-ext`: a 32-bit write clears bits 63:32

Statements about `Silmaril.Machine.AArch64.Litmus.Defs`. That module says what a litmus
test is here, how its words are pinned, and why the numbers of `w-zero-ext` were chosen.

The rule: "When the data size is 32 bits, the lower 32 bits of the register are used and
the upper 32 bits are ignored on a read and cleared to zero on a write." (Arm ARM
DDI 0487 M.d, C1.2.6.1, p. C1-351.)

## The statements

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

## What is not claimed

One step of this model on one initial state. The two negative statements exclude two
particular wrong states and no others; that the outcome is exactly `wZeroExtAfter` is
`wZeroExt_passes`. Nothing here compares the model with hardware or with another model.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

/-! ## The test is what it says -/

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

/-! ## The test passes -/

/-- **`w-zero-ext` passes.** One step from the initial state retires in `wZeroExtAfter`:
W1 + W2 = `0x7FFFFFFF + 1 = 0x80000000` is written to W0, which clears bits 63:32 of X0;
the flags, X1, X2 and the memory are unchanged; the PC is `0x1004`. -/
theorem wZeroExt_passes : wZeroExt.Passes := by
  change wZeroExt.initial.step = .retired ⟨wZeroExtAfter, wZeroExt.memory⟩
  rw [MState.step_of_fetch_decode wZeroExt_fetch (instr := .addSubShifted .w32 .add false
    0#5 1#5 2#5 .lsl 0#6) (by decide) (by decide)]
  rfl

/-! ## The expected state, read back -/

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

/-! ## The step is not one of the two wrong writes -/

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

end Silmaril.Machine.AArch64
