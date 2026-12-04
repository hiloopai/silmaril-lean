module

public import Silmaril.Machine.AArch64.Step.Defs
public import Silmaril.Machine.AArch64.Memory.Image.Thms
public import Silmaril.Machine.AArch64.Flags.Thms
import Silmaril.Proofs.Machine.AArch64.Step.FetchFault
import Silmaril.Proofs.Machine.AArch64.Step.LastAddress
import Silmaril.Proofs.Machine.AArch64.Step.Retired

/-!
# AArch64 step: when a fetch fails, how a step ends, and what each instruction does

Statements about `Silmaril.Machine.AArch64.Step.Defs`. Worked examples are in
`Silmaril.Machine.AArch64.Step.Examples.Thms`.

* **PC alignment.** `pcAligned_iff`: the test on PC bits `[1:0]`, which is how Arm states
  the rule, is the same as "the PC is a multiple of 4".
* **Fetch.** `fetch_eq_some_iff`: a fetch gives a word exactly when the PC is aligned and
  `fetchWord` gives that word. `fetch_eq_none_iff`: it fails exactly when the PC is
  misaligned or `fetchWord` fails. `fetch_eq_none_of_misaligned`,
  `fetch_eq_none_of_not_executable`: the two causes, one at a time.
  `fetch_eq_none_iff_of_wellFormed`: in a well-formed memory these are the only causes.
* **Fetch from an image.** `Image.fetch_memory`: a fetch from `Image.memory regions image`
  in list form. It is a member of the simp set `aarch64_image`, so the recipe
  `simp only [aarch64_image]` then `decide` of
  `Silmaril.Machine.AArch64.Memory.Image.Thms` checks a concrete `fetch` too.
* **The last instruction address.** `lastInstrAddress_add_four`: there `PC + 4`, added on
  64 bits, is 0. `add_four_overflows_iff`: among the aligned addresses it is the only one
  at which `PC + 4` passes the top of the address space.
* **How a step ends.** `MState.step_fetchFault`, `MState.step_fetchFault_of_misaligned`,
  `MState.step_fetchFault_of_not_executable`: a failed fetch gives `fetchFault`.
  `MState.step_unsupported_of_decode_none`, `MState.step_unsupported_of_last_address`: the
  two cases of `unsupported`. `MState.step_of_fetch_decode`: otherwise a step is
  `Instr.exec` of the decoded instruction. `MState.step_eq_fetchFault_iff`: a step gives
  `fetchFault` exactly when the fetch fails; `Instr.exec_ne_fetchFault`: no instruction
  gives it by itself. `MState.step_eq_retired_iff`: a step retires exactly when a word is
  fetched and decoded away from `lastInstrAddress` and `Instr.exec` retires.
  `MState.stepOpt_eq_some_iff`: `stepOpt` is the `retired` case of `step`.
* **What each instruction does.** `Instr.exec_add`, `Instr.exec_adds`, `Instr.exec_sub`,
  `Instr.exec_subs`, `Instr.exec_csel`, `Instr.exec_csinv`, `Instr.exec_ret`: the state
  after each of the seven instructions, written out. Each holds by `rfl`. They are
  statements about `Instr.exec` at every PC. At `lastInstrAddress` the six that advance the
  PC give PC 0, where Arm's PC is UNKNOWN; `MState.step` does not call `exec` there.
  `Instr.exec_add_eq`, `Instr.exec_sub_eq`: ADD and SUB with the result written as `+` and
  `-` on bit vectors, the wrapped sum and difference.
* **Shift.** `shiftReg_lsl`, `shiftReg_lsr`, `shiftReg_asr`, `shiftReg_ror`: the four
  cases of Arm's `ShiftReg`. `shiftReg_lsl_zero`: `LSL #0`, the form without a shift, is
  the register.

There is no statement that characterises `unsupported`, and none that holds for every
instruction of the slice (such as "memory is unchanged" or "the PC advances by 4"): later
instructions add cases to the first and are exceptions to the second.

This module imports `Silmaril.Machine.AArch64.Memory.Image.Thms` for the attribute
`aarch64_image` and `Image.fetchWord_memory`; the statements about `fetchWord` come with
it. The longer proofs are in `Silmaril.Proofs.Machine.AArch64.Step.FetchFault`,
`…Step.LastAddress` and `…Step.Retired`.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

open Silmaril.Process (Memory Region)

/-! ## PC alignment -/

/-- PC bits `[1:0]` are `00` (Arm's test, R_QCCWG and `AArch64_CheckPCAlignment`) exactly
when the PC is a multiple of 4. -/
theorem pcAligned_iff (pc : BitVec 64) : pc.extractLsb' 0 2 = 0b00#2 ↔ pc.toNat % 4 = 0 := by
  rw [← BitVec.toNat_inj]
  simp

/-! ## Fetch -/

/-- A fetch gives `word` exactly when the PC is aligned and the four bytes at the PC, read
with execute permission, are `word`. -/
theorem fetch_eq_some_iff {memory : Memory} {pc : BitVec 64} {word : BitVec 32} :
    fetch memory pc = some word ↔
      pc.extractLsb' 0 2 = 0b00#2 ∧ fetchWord memory pc = some word := by
  unfold fetch
  split <;> simp [*]

/-- A fetch fails exactly when the PC is misaligned or the four-byte read with execute
permission fails. `fetchWord_eq_none_iff_bytes` says when the read fails. -/
theorem fetch_eq_none_iff {memory : Memory} {pc : BitVec 64} :
    fetch memory pc = none ↔ pc.extractLsb' 0 2 ≠ 0b00#2 ∨ fetchWord memory pc = none := by
  unfold fetch
  split <;> simp [*]

/-- A fetch at a misaligned PC fails, whatever the memory holds there. -/
theorem fetch_eq_none_of_misaligned {memory : Memory} {pc : BitVec 64}
    (misaligned : pc.extractLsb' 0 2 ≠ 0b00#2) : fetch memory pc = none :=
  fetch_eq_none_iff.mpr (.inl misaligned)

/-- A fetch fails if the four bytes at the PC may not be executed.

The hypothesis covers both "no region" and "a region without execute permission":
`memory.Permitted .execute pc.toNat 4` needs each of the four bytes to lie below `2^64` and
in a region that allows execution. Read permission does not occur in it: a fetch needs
execute permission only, and bytes that may be read but not executed cannot be fetched. -/
theorem fetch_eq_none_of_not_executable {memory : Memory} {pc : BitVec 64}
    (denied : ¬ memory.Permitted .execute pc.toNat 4) : fetch memory pc = none :=
  fetch_eq_none_iff.mpr (.inr (fetchWord_eq_none_iff_bytes.mpr (.inl denied)))

/-- In a well-formed memory, a fetch fails exactly when the PC is misaligned or the four
bytes at the PC may not be executed. This is the exact form.

Without well-formedness there is a third cause: a byte that a region maps as executable
but that has no stored value (`fetchWord_eq_none_iff_bytes`; see "A mapped byte with no
stored value makes a read fail" in `Silmaril.Machine.AArch64.Memory.Defs`).
`Memory.WellFormed` excludes it. -/
theorem fetch_eq_none_iff_of_wellFormed {memory : Memory} {pageSize : Nat}
    (wellFormed : memory.WellFormed pageSize) {pc : BitVec 64} :
    fetch memory pc = none ↔
      pc.extractLsb' 0 2 ≠ 0b00#2 ∨ ¬ memory.Permitted .execute pc.toNat 4 := by
  rw [fetch_eq_none_iff, fetchWord_eq_none_iff_of_wellFormed wellFormed]

/-! ## Fetch from an image -/

/-- A fetch from an image-backed memory, in list form: the alignment test, then four bytes
with execute permission by list lookup. A member of the simp set `aarch64_image`, so
`simp only [aarch64_image]` then `decide` checks a concrete `fetch`. -/
@[aarch64_image]
theorem Image.fetch_memory (regions : List Region) (image : Image) (pc : BitVec 64) :
    fetch (Image.memory regions image) pc =
      if pc.extractLsb' 0 2 = 0b00#2 then Image.checkedRead regions image .execute pc 4
      else none := by
  rw [fetch, Image.fetchWord_memory]

/-! ## The last instruction address -/

/-- At `lastInstrAddress`, `PC + 4` added on 64 bits is 0: the address calculation after
the instruction has passed `0xFFFF_FFFF_FFFF_FFFF`, where Arm's PC "becomes UNKNOWN" (Arm
ARM D7.2.1, p. D7-7640). -/
theorem lastInstrAddress_add_four : lastInstrAddress + 4 = 0#64 := by decide

/-- For an aligned PC, `PC + 4` passes the top of the address space exactly at
`lastInstrAddress`. This is why `MState.step` singles out that one address
(`MState.step_unsupported_of_last_address`). -/
theorem add_four_overflows_iff {pc : BitVec 64} (aligned : pc.toNat % 4 = 0) :
    2 ^ 64 ≤ pc.toNat + 4 ↔ pc = lastInstrAddress :=
  Silmaril.Proofs.Machine.AArch64.Step.add_four_overflows_iff aligned

/-! ## How a step ends -/

namespace MState

/-- A step whose fetch fails gives `fetchFault`. -/
theorem step_fetchFault {m : MState} (h : fetch m.memory m.core.pc = none) :
    m.step = .fetchFault := by
  simp [MState.step, h]

/-- A step at a misaligned PC gives `fetchFault` (Arm: PC Alignment exception, R_SJLDM),
whatever the memory holds there. -/
theorem step_fetchFault_of_misaligned {m : MState}
    (misaligned : m.core.pc.extractLsb' 0 2 ≠ 0b00#2) : m.step = .fetchFault :=
  step_fetchFault (fetch_eq_none_of_misaligned misaligned)

/-- A step whose four bytes at the PC may not be executed gives `fetchFault` (Arm:
Instruction Abort when the PC is aligned; at a misaligned PC the PC Alignment exception
comes first). As in `fetch_eq_none_of_not_executable`, this covers both "no region"
and "a region without execute permission", and read permission does not occur. -/
theorem step_fetchFault_of_not_executable {m : MState}
    (denied : ¬ m.memory.Permitted .execute m.core.pc.toNat 4) : m.step = .fetchFault :=
  step_fetchFault (fetch_eq_none_of_not_executable denied)

/-- A step that fetches a word `decode` does not decode gives `unsupported word`: the model
makes no claim. This is not a claim that hardware raises an Undefined Instruction
exception for the word. -/
theorem step_unsupported_of_decode_none {m : MState} {word : BitVec 32}
    (fetched : fetch m.memory m.core.pc = some word) (undecoded : decode word = none) :
    m.step = .unsupported word := by
  simp [MState.step, fetched, undecoded]

/-- A step at `lastInstrAddress` (`0xFFFF_FFFF_FFFF_FFFC`) whose fetch succeeds gives
`unsupported word`, whatever the word is.

"If the address calculation performed after executing an instruction overflows
0xFFFF_FFFF_FFFF_FFFF, the program counter becomes UNKNOWN." (Arm ARM D7.2.1, p. D7-7640.)
At this PC the calculation `PC + 4` overflows, so the model makes no claim about the step.
This holds for RET as well, which sets the PC itself: `unsupported` is wider than what Arm
leaves open (see "The last instruction address" in `Silmaril.Machine.AArch64.Step.Defs`). -/
theorem step_unsupported_of_last_address {m : MState} {word : BitVec 32}
    (fetched : fetch m.memory m.core.pc = some word) (last : m.core.pc = lastInstrAddress) :
    m.step = .unsupported word := by
  simp only [MState.step, fetched]
  split <;> simp [last]

/-- A step that fetches `word`, decodes it to `instr`, and is not at `lastInstrAddress`, is
`instr.exec`. -/
theorem step_of_fetch_decode {m : MState} {word : BitVec 32} {instr : Instr}
    (fetched : fetch m.memory m.core.pc = some word) (decoded : decode word = some instr)
    (notLast : m.core.pc ≠ lastInstrAddress) : m.step = instr.exec m := by
  simp [MState.step, fetched, decoded, notLast]

/-- A step gives `fetchFault` exactly when the fetch fails: the PC is misaligned or
`fetchWord` fails (`fetch_eq_none_iff`). No instruction gives `fetchFault` by itself. -/
theorem step_eq_fetchFault_iff {m : MState} :
    m.step = .fetchFault ↔ fetch m.memory m.core.pc = none :=
  Silmaril.Proofs.Machine.AArch64.Step.step_eq_fetchFault_iff

/-- A step retires with `next` exactly when it fetches a word, decodes it to an
instruction, is not at `lastInstrAddress`, and `Instr.exec` of that instruction retires
with `next`. This takes a retired step back to the instruction that was executed. -/
theorem step_eq_retired_iff {m next : MState} :
    m.step = .retired next ↔
      ∃ word instr, fetch m.memory m.core.pc = some word ∧ decode word = some instr ∧
        m.core.pc ≠ lastInstrAddress ∧ instr.exec m = .retired next :=
  Silmaril.Proofs.Machine.AArch64.Step.step_eq_retired_iff

/-- `stepOpt` gives `some next` exactly when the step is `retired next`. -/
theorem stepOpt_eq_some_iff {m next : MState} :
    m.stepOpt = some next ↔ m.step = .retired next := by
  cases h : m.step <;> simp [MState.stepOpt, h]

end MState

/-! ## What each instruction does

Each equation is the instruction page's Operation section with the PC advanced, written
with the register accessors; each holds by `rfl`. The Arm lines are quoted at
`Instr.exec`. -/

namespace Instr

variable (m : MState)

/-- Executing an instruction never gives `fetchFault`: that outcome is for the fetch. -/
theorem exec_ne_fetchFault (instr : Instr) : instr.exec m ≠ .fetchFault :=
  Silmaril.Proofs.Machine.AArch64.Step.exec_ne_fetchFault instr m

/-- ADD (shifted register), `add_addsub_shift.xml:213-219`: `Rd = Rn + ShiftReg(Rm)`, no
flag write, `PC + 4`. -/
theorem exec_add (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
    (Instr.addSubShifted w .add false rd rn rm shift amount).exec m =
      .retired ⟨(m.core.writeX w rd (addWithCarry (m.core.readX w rn)
        (shiftReg m.core w rm shift amount.toNat) false).1).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- ADDS (shifted register), `adds_addsub_shift.xml:227-236`: as ADD, and the flags are
those of the same `AddWithCarry`. -/
theorem exec_adds (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
    (Instr.addSubShifted w .add true rd rn rm shift amount).exec m =
      .retired ⟨((m.core.writeX w rd (addWithCarry (m.core.readX w rn)
          (shiftReg m.core w rm shift amount.toNat) false).1).setNZCV
        (addWithCarry (m.core.readX w rn)
          (shiftReg m.core w rm shift amount.toNat) false).2).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- SUB (shifted register), `sub_addsub_shift.xml:226-232`:
`Rd = Rn + NOT ShiftReg(Rm) + 1`, no flag write, `PC + 4`. -/
theorem exec_sub (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
    (Instr.addSubShifted w .sub false rd rn rm shift amount).exec m =
      .retired ⟨(m.core.writeX w rd (addWithCarry (m.core.readX w rn)
        (~~~shiftReg m.core w rm shift amount.toNat) true).1).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- SUBS (shifted register), `subs_addsub_shift.xml:231-240`: as SUB, and the flags are
those of the same `AddWithCarry`. -/
theorem exec_subs (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
    (Instr.addSubShifted w .sub true rd rn rm shift amount).exec m =
      .retired ⟨((m.core.writeX w rd (addWithCarry (m.core.readX w rn)
          (~~~shiftReg m.core w rm shift amount.toNat) true).1).setNZCV
        (addWithCarry (m.core.readX w rn)
          (~~~shiftReg m.core w rm shift amount.toNat) true).2).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- ADD writes the wrapped sum: `AddWithCarry` with carry-in 0 gives `Rn + ShiftReg(Rm)`
modulo `2^datasize` (`addWithCarry_false_fst`). -/
theorem exec_add_eq (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
    (Instr.addSubShifted w .add false rd rn rm shift amount).exec m =
      .retired ⟨(m.core.writeX w rd (m.core.readX w rn +
        shiftReg m.core w rm shift amount.toNat)).setPC (m.core.pc + 4), m.memory⟩ := by
  rw [exec_add, addWithCarry_false_fst]

/-- SUB writes the wrapped difference: `AddWithCarry` of `Rn`, `NOT ShiftReg(Rm)` and
carry-in 1 gives `Rn - ShiftReg(Rm)` modulo `2^datasize` (`addWithCarry_not_true_fst`). -/
theorem exec_sub_eq (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
    (Instr.addSubShifted w .sub false rd rn rm shift amount).exec m =
      .retired ⟨(m.core.writeX w rd (m.core.readX w rn -
        shiftReg m.core w rm shift amount.toNat)).setPC (m.core.pc + 4), m.memory⟩ := by
  rw [exec_sub, addWithCarry_not_true_fst]

/-- CSEL, `csel.xml:241-248`: `Rd = Rn` if the condition holds on the incoming flags,
otherwise `Rd = Rm`; `PC + 4`. -/
theorem exec_csel (w : Width) (rd rn rm : Reg) (cond : BitVec 4) :
    (Instr.condSelect w .csel rd rn rm cond).exec m =
      .retired ⟨(m.core.writeX w rd (if condHolds cond m.core.nzcv then m.core.readX w rn
        else m.core.readX w rm)).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- CSINV, `csinv.xml:258-265`: `Rd = Rn` if the condition holds on the incoming flags,
otherwise `Rd = NOT Rm`; `PC + 4`. -/
theorem exec_csinv (w : Width) (rd rn rm : Reg) (cond : BitVec 4) :
    (Instr.condSelect w .csinv rd rn rm cond).exec m =
      .retired ⟨(m.core.writeX w rd (if condHolds cond m.core.nzcv then m.core.readX w rn
        else ~~~(m.core.readX w rm))).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- RET, `ret.xml:106-116`: the PC becomes the 64-bit value of register `rn`, read with
`X{}`; nothing else changes. The target is not checked for alignment. -/
theorem exec_ret (rn : Reg) :
    (Instr.ret rn).exec m = .retired ⟨m.core.setPC (m.core.readX .w64 rn), m.memory⟩ :=
  rfl

end Instr

/-! ## Shift -/

/-- `ShiftType_LSL`: `LSL(X{}(m), amount)`, zeros shifted in from the right. -/
theorem shiftReg_lsl (s : State) (w : Width) (m : Reg) (amount : Nat) :
    shiftReg s w m .lsl amount = s.readX w m <<< amount := rfl

/-- `ShiftType_LSR`: `LSR(X{}(m), amount)`, zeros shifted in from the left. -/
theorem shiftReg_lsr (s : State) (w : Width) (m : Reg) (amount : Nat) :
    shiftReg s w m .lsr amount = s.readX w m >>> amount := rfl

/-- `ShiftType_ASR`: `ASR(X{}(m), amount)`, copies of the sign bit shifted in from the
left. -/
theorem shiftReg_asr (s : State) (w : Width) (m : Reg) (amount : Nat) :
    shiftReg s w m .asr amount = (s.readX w m).sshiftRight amount := rfl

/-- `ShiftType_ROR`: `ROR(X{}(m), amount)`, the bits shifted out on the right come back in
on the left. -/
theorem shiftReg_ror (s : State) (w : Width) (m : Reg) (amount : Nat) :
    shiftReg s w m .ror amount = (s.readX w m).rotateRight amount := rfl

/-- `LSL #0` leaves the register value as it is. This is the form the assembler writes
without a shift, for example `ADDS W0, W0, W1`. -/
theorem shiftReg_lsl_zero (s : State) (w : Width) (m : Reg) :
    shiftReg s w m .lsl 0 = s.readX w m := by
  simp [shiftReg]

end Silmaril.Machine.AArch64
