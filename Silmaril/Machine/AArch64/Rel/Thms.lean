module

public import Silmaril.Machine.AArch64.Decode.Thms
public import Silmaril.Machine.AArch64.Rel.Defs
public import Silmaril.Machine.AArch64.State.Thms
public import Silmaril.Machine.AArch64.Step.Thms
import Silmaril.Proofs.Machine.AArch64.Rel.Exec
import Silmaril.Proofs.Machine.AArch64.Rel.Step

/-!
# AArch64 written as rules: agreement with the runner, and what the rules give

Statements about the two relations of `Silmaril.Machine.AArch64.Rel.Defs`: `ExecRel`, the
rules for one decoded instruction, and `Step`, the rules for a whole step. The runner is
`Instr.exec` and `MState.step` of `Silmaril.Machine.AArch64.Step.Defs`. Worked examples are
in `Silmaril.Machine.AArch64.Rel.Examples.Thms`.

**One decoded instruction.**

* `ExecRel.exec_eq`: an outcome the rules allow is the outcome of the runner.
* `ExecRel.of_exec`: the outcome of the runner is allowed by the rules.
* `ExecRel.iff_exec`: the two together. `ExecRel instr m o` holds exactly when
  `instr.exec m = o`.
* `ExecRel.unique`: the rules allow at most one outcome for an instruction in a state.
* `ExecRel.ret_inv`, `ExecRel.add_inv`, `ExecRel.adds_inv`, `ExecRel.sub_inv`,
  `ExecRel.subs_inv`, `ExecRel.csel_inv`, `ExecRel.csinv_inv`, `ExecRel.orr_inv`,
  `ExecRel.bCond_inv`, `ExecRel.cbz_inv`, `ExecRel.cbnz_inv`, `ExecRel.movz_inv`,
  `ExecRel.nop_inv`, `ExecRel.ldrb_offset_inv`, `ExecRel.ldrb_pre_inv`,
  `ExecRel.ldrb_post_inv`, `ExecRel.brk_inv`, `ExecRel.addImm_inv`,
  `ExecRel.ldr_offset_inv`, `ExecRel.ldr_pre_inv`, `ExecRel.ldr_post_inv`,
  `ExecRel.str_offset_inv`, `ExecRel.str_pre_inv`, `ExecRel.str_post_inv`: each kind of
  instruction read backwards. If the rules allow an outcome, it is the outcome of the rule
  for that instruction; for a select, a conditional branch, a compare and branch, a load or
  a store, of one of its two rules, with that rule's premise. `ExecRel.dataFault_inv`: the
  outcome `dataFault` comes only from a load or a store (LDRB, LDR, STR) whose access
  fails. `ExecRel.dataFault_iff`: for a load or a store the rules allow `dataFault` exactly
  when its access fails (`LoadStoreOp.AccessFails`). `ExecRel.trapped_inv`: the outcome
  `trapped imm` comes only from a BRK with the immediate `imm`. `ExecRel.ne_unsupported`:
  no rule gives `unsupported`. They are proved from the rules alone, by cases, without the
  runner.

**A whole step.**

* `Step.step_eq`: an outcome the rules allow is the outcome of `MState.step`.
* `Step.of_step`: the outcome of `MState.step` is allowed by the rules.
* `Step.iff_step`: the two together. `Step m o` holds exactly when `m.step = o`.
* `Step.unique`: the rules allow at most one outcome for a step in a state.
* `Step.eq_fetchFault_of_fetch_none`, `Step.eq_unsupported_of_decode_none`,
  `Step.eq_unsupported_of_last_address`, `Step.eq_unsupported_of_sp_misaligned`,
  `Step.execRel_of_fetch_decode`: the five rules read backwards. Under the premises of a
  rule, the rules allow only what that rule gives. For the rule `executes` the premises
  include that the stack pointer is a multiple of 16 if the instruction is a load or a
  store that uses it as its base.
* `Step.retired_inv`, `Step.execRel_of_retired`: a step that retires fetched a word,
  decoded it, was not at `lastInstrAddress`, had an aligned stack pointer if the
  instruction is a load or a store that uses it as its base, and executed the instruction
  by a rule of `ExecRel`.
* `Step.dataFault_inv`: a step that ends in `dataFault` did the same with a load or a
  store (LDRB, LDR, STR) whose access failed.
* `Step.trapped_inv`: a step that ends in `trapped imm` fetched a word that decodes to
  `BRK #imm`, away from `lastInstrAddress`.

  These nine are proved from the rules alone, by cases, without the runner.

**What the rules give.** Twenty-nine facts about what an instruction leaves or clears.
Eight are about add and subtract, the selects, ORR and B.cond, each for `ExecRel` and for
`Step`. Eight are about CBZ, CBNZ, MOVZ, NOP and LDRB: all eight for `ExecRel`, and five
of them for `Step` as well. Five are about ADD (immediate): all five for `ExecRel`, and
one of them for `Step` as well. Eight are about LDR, STR and the memory: all eight for
`ExecRel`, and five of them for `Step` as well. These 48 statements are proved from the
rules, by cases, without the runner. Three more statements, `MState.step_addSub_w32_high`,
`MState.step_eq_dataFault_iff` and `MState.step_eq_trapped_iff`, are about the runner and
go through `Step.iff_step`.

* `ExecRel.addSub_w32_high`, `ExecRel.condSelect_w32_high`, `Step.addSub_w32_high`,
  `Step.condSelect_w32_high`: after a 32-bit ADD, ADDS, SUB, SUBS, CSEL or CSINV, bits
  63:32 of the destination register are zero.
* `ExecRel.addSub_zr_dest`, `ExecRel.condSelect_zr_dest`, `Step.addSub_zr_dest`,
  `Step.condSelect_zr_dest`: with register 31 as the destination, the registers, the stack
  pointer and the memory stay as they were. CMP is the case SUBS.
* `ExecRel.csinv_zr_else`, `Step.csinv_zr_else`: CSINV with the zero register as the second
  operand and a condition that does not hold writes all ones.
* `ExecRel.logicalShifted_w32_high`, `Step.logicalShifted_w32_high`: after a 32-bit ORR
  (shifted register), bits 63:32 of the destination register are zero.
* `ExecRel.logicalShifted_zr_dest`, `Step.logicalShifted_zr_dest`: ORR (shifted register)
  with register 31 as the destination leaves the registers, the stack pointer and the
  memory as they were.
* `ExecRel.bCond_pc_only`, `Step.bCond_pc_only`: B.cond changes the PC and nothing else,
  whether or not the branch is taken.
* `ExecRel.compareBranch_pc_only`, `Step.compareBranch_pc_only`: CBZ and CBNZ change the
  PC and nothing else, whether or not the branch is taken.
* `ExecRel.nop_pc_only`: NOP advances the PC by 4 and changes nothing else.
* `ExecRel.moveWide_frame`: MOVZ leaves the memory, the flags and the stack pointer.
* `ExecRel.moveWide_w32_high`, `Step.moveWide_w32_high`: after a 32-bit MOVZ, bits 63:32
  of the destination register are zero.
* `ExecRel.moveWide_zr_dest`: MOVZ with register 31 as the destination changes the PC
  only.
* `ExecRel.ldrb_frame`, `Step.ldrb_frame`: LDRB changes neither the memory nor the flags.
* `ExecRel.ldrb_high` and `Step.ldrb_high` show that LDRB clears bits 63:8 of the target
  register. The `ExecRel` theorem assumes an unsigned offset, distinct registers or target
  register 31. Every decoded LDRB satisfies this condition.
* `ExecRel.ldrb_zr_fault`, `Step.ldrb_zr_fault`: a load into register 31 whose byte cannot
  be read still ends in `dataFault`.
* `ExecRel.addImm_frame`: ADD (immediate) leaves the memory and the flags, and advances the
  PC by 4.
* `ExecRel.addImm_sp_dest`, `Step.addImm_sp_dest`: ADD (immediate) with register 31 as the
  destination writes the stack pointer and changes no X register.
* `ExecRel.addImm_x_dest`: with another destination it leaves the stack pointer.
* `ExecRel.addImm_sp_source`: with register 31 as the source its first operand is the stack
  pointer.
* `ExecRel.addImm_w32_high`: after a 32-bit ADD (immediate), bits 63:32 of the destination
  are zero, of the stack pointer too.
* `ExecRel.ldr_frame`: LDR changes neither the memory nor the flags.
* `ExecRel.ldr_w32_high`, `Step.ldr_w32_high`: after a 32-bit LDR, bits 63:32 of the target
  register are zero; for one decoded instruction unless it has writeback and its target is
  its base and not register 31, and for a whole step always.
* `ExecRel.ldr_zr_fault`, `Step.ldr_zr_fault`: an LDR into register 31 whose bytes cannot
  be read still ends in `dataFault`.
* `ExecRel.eq_dataFault_of_accessFails`, `Step.eq_dataFault_of_accessFails`: a load or a
  store whose access fails ends in `dataFault` and in nothing else, in every form.
* `ExecRel.str_frame`: STR leaves the flags and every register but its base.
* `ExecRel.str_offset_core`: STR with an unsigned offset changes the PC and the memory
  only.
* `ExecRel.str_memory`, `Step.str_memory`: the memory after a STR is the one that `store`
  gives at the address of the form.
* `ExecRel.memory_unchanged`, `Step.memory_unchanged`: every instruction but STR leaves the
  memory as it was.
* `MState.step_addSub_w32_high`: the first fact for the runner. It shows how
  `Step.iff_step` carries a statement about the rules over to `MState.step`.
* `MState.step_eq_dataFault_iff`: `MState.step` gives `dataFault` exactly when a word is
  fetched that decodes to an LDRB, LDR or STR, away from `lastInstrAddress`, with the stack
  pointer aligned if it is the base, and the access fails.
* `MState.step_eq_trapped_iff`: `MState.step` gives `trapped imm` exactly when a word is
  fetched that decodes to `BRK #imm`, away from `lastInstrAddress`.

**What the rules state the flags, the conditions, the offsets and the values with.** The
rules state the flags with `Spec.addWithCarry`, Arm's `AddWithCarry` over `Nat` and `Int`,
and the conditions with `Spec.condHolds`, the table of condition codes
(`Silmaril.Machine.AArch64.Flags.Defs`). They state the offset of a taken B.cond, CBZ or
CBNZ with `Spec.branchOffset`, `imm19` times 4 as a whole number, the value of MOVZ with
`Spec.moveWideValue`, `imm16` times `2^(16 × hw)` (`Silmaril.Machine.AArch64.Step.Defs`),
the immediate of ADD (immediate) with `Spec.addSubImmValue`, `imm12` or `imm12` times 4096,
the zero test of CBZ and CBNZ, the offsets of LDRB, LDR and STR, the extended byte of LDRB
and the value that LDR loads and STR stores on numbers (`.toNat`, `.toInt`), the number of
bytes of LDR and STR as `w.bits / 8`, and the alignment of the stack pointer as `mod 16`.
So a statement about `ExecRel` or `Step` already is a statement in these terms; nothing
more is proved here for that.

## What agreement shows

The pieces that the rules and the runner state differently, each with the theorem that
proves the two forms equal (the table of `Silmaril.Machine.AArch64.Rel.Defs`):

| Piece | In the rules | In the runner | Proved equal by |
|---|---|---|---|
| flags | `Spec.addWithCarry` | `addWithCarry` | `addWithCarry_eq_spec_of_pos` |
| conditions | `Spec.condHolds` | `condHolds` | `condHolds_eq_spec` |
| branch offset | `imm19 × 4` | `SignExtend(imm19:'00')` | `branchOffset_eq_spec` |
| zero test of CBZ, CBNZ | `.toNat = 0` | `== 0` | `isZero_iff` |
| MOVZ value | `imm16 × 2^(16 × hw)` | shift | `moveWideValue_eq_spec` |
| ADD immediate | `imm12`, `× 4096` with `LSL #12` | concatenation, `ZeroExtend` | (2) |
| LDR, STR unsigned offset | `(w.bits / 8) × imm12` | shift by `scale` | (3) |
| LDR, STR byte count | `w.bits / 8` | 4 or 8, by cases on `w` | (4) |
| LDR, STR value | `ofNat … value.toNat` | the vector itself | (4) |
| LDRB offsets | `ofNat imm12.toNat`, `ofInt imm9.toInt` | `setWidth`, `signExtend` | (1) |
| the loaded byte, extended | `ofNat 32 byte.toNat` | `setWidth 32` | `zeroExtend_byte_eq` |
| SP test (in `Step`) | `mod 16` | bits 3:0 | `spAligned_iff` |

(1) is `IndexMode.offset_eq_spec`, (2) is `addSubImmValue_eq_spec`, (3) is
`ldr_offset_eq_spec` and `str_offset_eq_spec`, and (4) is `loadWidth_eq` and
`storeWidth_eq`. Only the flags, the conditions, the branch offset, the MOVZ value, the ADD
immediate and the unsigned offset of LDR and STR are computed in a second way; the bridges
for the zero test, the LDRB offsets, the extended byte, the byte count and the value of LDR
and STR, and the SP test are identities between two ways of writing the same thing. The
proof adds no new arithmetic evidence beyond these theorems, which are in
`Silmaril.Machine.AArch64.Flags.Thms` (the first two) and
`Silmaril.Machine.AArch64.Step.Thms`. It shows that the rules and the runner put the pieces
together in the same way: which registers are read, whether the second operand is
inverted, what the carry-in is, whether the flags are written, which branch a select
takes, whether a conditional branch or a compare and branch is taken, and what the PC
becomes. For LDRB it shows that they pick the same address, the same extension and the
same writeback for each form, and the same order of the register write and the writeback.
For LDR it shows the same, with the same number of bytes and the same scaled offset; for
STR, that they store the same bytes of the same register at the same address, give the
same memory and write back the same base. For ADD (immediate) it shows that they read the
same source, write the same destination, add with carry-in 0 and write no flag. For a whole
step, `Step.iff_step` shows in addition that the rules and the runner end a step in the
same way: `fetchFault` when no word is fetched, `unsupported` when the word is not decoded,
the PC is `lastInstrAddress`, or the instruction is a load or a store through a misaligned
stack pointer, and otherwise the outcome of the decoded instruction.

## What agreement does not show

* **The decoder.** Both sides of `ExecRel.iff_exec` take a decoded `Instr`. Both sides of
  `Step.iff_step` call the same `decode`. Whether a word decodes to the right `Instr` is
  no part of either.
* **Anything about hardware.** Both sides are written by hand from the Arm text.
* **The shared pieces.** `loadByte`, `load`, `store`, `State.readX`, `State.readXSP`,
  `State.writeX`, `State.writeXSP`, `State.setPC`, `State.setNZCV` and `shiftReg` have no
  second version. The rules and the runner use the same ten functions, so a mistake in one
  of them would be in both. That covers the byte order and the permission tests of LDR and
  STR, that a store is all-or-nothing, that no alignment is tested, and that the register
  STR stores is read with 31 as the zero register. The same holds for the `|||` of ORR: the
  rule `orr` and the runner are the same expression, so for ORR agreement shows nothing
  about the operation itself; and for NOP and for BRK. That register 31 is the stack
  pointer for both registers of ADD (immediate) is in the shared `State.readXSP` and
  `State.writeXSP`, so agreement does not check it either. For `Step.iff_step` the same
  holds for `fetch`, `decode`, `lastInstrAddress` and `Instr.checksSPAlignment`: the rules
  of `Step` and `MState.step` use the same four, so the theorem does not check them. That
  covers the alignment test, the permission test and the byte order of a fetch, the choice
  of `lastInstrAddress`, the permission tests of a load and of a store, and which
  instructions are guarded against a misaligned stack pointer.
* **That the read of an LDRB or LDR comes before its writes, and the write of an STR
  before its writeback.** A failed read or write ends in `dataFault`, which has no state,
  in the rules and in the runner alike. So there is one description of that order, not
  two. The order is not observable in the model: every order gives the same `dataFault`,
  so no example can show it either.
* **A mistake made the same way twice.** The rules and the runner were written from the
  same Arm lines and have the same shape, so the proof is a rewrite. A reading mistake
  that is in both would pass (module documentation of `…Rel.Defs`).
* **A whole step, for the `ExecRel` statements.** They are about `Instr.exec`, at every PC
  and at every value of the stack pointer. Fetch, decode, the guard at `lastInstrAddress`
  and the guard for a load or a store through a misaligned stack pointer are no part of
  them. Those are in the rules of `Step` and in the statements about `Step`.

The longer proofs are in `Silmaril.Proofs.Machine.AArch64.Rel.Exec` and
`Silmaril.Proofs.Machine.AArch64.Rel.Step`.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

/-- If the rules allow the outcome `o` for `instr` in the state `m`, the runner gives `o`. -/
theorem ExecRel.exec_eq {instr : Instr} {m : MState} {o : Outcome} (h : ExecRel instr m o) :
    instr.exec m = o :=
  Silmaril.Proofs.Machine.AArch64.Rel.exec_eq_of_execRel h

/-- The rules allow the outcome of the runner, for every instruction and every state. So
the rules allow at least one outcome everywhere. -/
theorem ExecRel.of_exec (instr : Instr) (m : MState) : ExecRel instr m (instr.exec m) :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_exec instr m

/-- The rules and the runner agree: the rules allow the outcome `o` for `instr` in the
state `m` exactly when the runner gives `o`. This does not cover the decoder, and it says
nothing about hardware (module documentation). -/
theorem ExecRel.iff_exec {instr : Instr} {m : MState} {o : Outcome} :
    ExecRel instr m o ↔ instr.exec m = o :=
  ⟨ExecRel.exec_eq, fun h => h ▸ ExecRel.of_exec instr m⟩

/-- The rules allow at most one outcome for an instruction in a state. -/
theorem ExecRel.unique {instr : Instr} {m : MState} {o₁ o₂ : Outcome}
    (h₁ : ExecRel instr m o₁) (h₂ : ExecRel instr m o₂) : o₁ = o₂ :=
  h₁.exec_eq.symm.trans h₂.exec_eq

/-! ## The rules read backwards

Proved from the rules, by cases; `Instr.exec` is not used. -/

section Inversion

variable {m : MState} {o : Outcome} {w : Width} {rd rn rm rt : Reg} {shift : ShiftType}
  {amount : BitVec 6} {cond : BitVec 4} {imm19 : BitVec 19} {imm16 : BitVec 16}
  {hw : BitVec 2} {imm12 : BitVec 12} {imm9 : BitVec 9} {shift12 : Bool} {instr : Instr}

/-- RET: the only outcome the rules allow is the one of the rule `ret`. -/
theorem ExecRel.ret_inv (h : ExecRel (.ret rn) m o) :
    o = .retired ⟨m.core.setPC (m.core.readX .w64 rn), m.memory⟩ := by
  cases h; rfl

/-- ADD: the only outcome the rules allow is the one of the rule `add`. -/
theorem ExecRel.add_inv (h : ExecRel (.addSubShifted w .add false rd rn rm shift amount) m o) :
    o = .retired ⟨(m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
      (shiftReg m.core w rm shift amount.toNat) false).1).setPC (m.core.pc + 4), m.memory⟩ := by
  cases h; rfl

/-- ADDS: the only outcome the rules allow is the one of the rule `adds`. -/
theorem ExecRel.adds_inv (h : ExecRel (.addSubShifted w .add true rd rn rm shift amount) m o) :
    o = .retired ⟨((m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
        (shiftReg m.core w rm shift amount.toNat) false).1).setNZCV
      (Spec.addWithCarry (m.core.readX w rn)
        (shiftReg m.core w rm shift amount.toNat) false).2).setPC (m.core.pc + 4), m.memory⟩ := by
  cases h; rfl

/-- SUB: the only outcome the rules allow is the one of the rule `sub`. -/
theorem ExecRel.sub_inv (h : ExecRel (.addSubShifted w .sub false rd rn rm shift amount) m o) :
    o = .retired ⟨(m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
      (~~~shiftReg m.core w rm shift amount.toNat) true).1).setPC (m.core.pc + 4), m.memory⟩ := by
  cases h; rfl

/-- SUBS: the only outcome the rules allow is the one of the rule `subs`. -/
theorem ExecRel.subs_inv (h : ExecRel (.addSubShifted w .sub true rd rn rm shift amount) m o) :
    o = .retired ⟨((m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
        (~~~shiftReg m.core w rm shift amount.toNat) true).1).setNZCV
      (Spec.addWithCarry (m.core.readX w rn)
        (~~~shiftReg m.core w rm shift amount.toNat) true).2).setPC (m.core.pc + 4), m.memory⟩ := by
  cases h; rfl

/-- CSEL: either the condition holds and the outcome is that of `cselHolds`, or it does not
hold and the outcome is that of `cselElse`. -/
theorem ExecRel.csel_inv (h : ExecRel (.condSelect w .csel rd rn rm cond) m o) :
    (Spec.condHolds cond m.core.nzcv = true ∧ o =
        .retired ⟨(m.core.writeX w rd (m.core.readX w rn)).setPC (m.core.pc + 4), m.memory⟩) ∨
      (Spec.condHolds cond m.core.nzcv = false ∧ o =
        .retired ⟨(m.core.writeX w rd (m.core.readX w rm)).setPC (m.core.pc + 4), m.memory⟩) := by
  cases h with
  | cselHolds _ _ _ _ holds => exact .inl ⟨holds, rfl⟩
  | cselElse _ _ _ _ fails => exact .inr ⟨fails, rfl⟩

/-- CSINV: either the condition holds and the outcome is that of `csinvHolds`, or it does
not hold and the outcome is that of `csinvElse`. -/
theorem ExecRel.csinv_inv (h : ExecRel (.condSelect w .csinv rd rn rm cond) m o) :
    (Spec.condHolds cond m.core.nzcv = true ∧ o =
        .retired ⟨(m.core.writeX w rd (m.core.readX w rn)).setPC (m.core.pc + 4), m.memory⟩) ∨
      (Spec.condHolds cond m.core.nzcv = false ∧ o = .retired
        ⟨(m.core.writeX w rd (~~~(m.core.readX w rm))).setPC (m.core.pc + 4), m.memory⟩) := by
  cases h with
  | csinvHolds _ _ _ _ holds => exact .inl ⟨holds, rfl⟩
  | csinvElse _ _ _ _ fails => exact .inr ⟨fails, rfl⟩

/-- ORR (shifted register): the only outcome the rules allow is the one of the rule
`orr`. -/
theorem ExecRel.orr_inv (h : ExecRel (.logicalShifted w .orr rd rn rm shift amount) m o) :
    o = .retired ⟨(m.core.writeX w rd (m.core.readX w rn |||
      shiftReg m.core w rm shift amount.toNat)).setPC (m.core.pc + 4), m.memory⟩ := by
  cases h; rfl

/-- B.cond: either the condition holds and the outcome is that of `bCondTaken`, with the PC
at the address of the instruction plus the offset, or it does not hold and the outcome is
that of `bCondNotTaken`, with the PC advanced by 4. -/
theorem ExecRel.bCond_inv (h : ExecRel (.bCond cond imm19) m o) :
    (Spec.condHolds cond m.core.nzcv = true ∧ o =
        .retired ⟨m.core.setPC (m.core.pc + Spec.branchOffset imm19), m.memory⟩) ∨
      (Spec.condHolds cond m.core.nzcv = false ∧ o =
        .retired ⟨m.core.setPC (m.core.pc + 4), m.memory⟩) := by
  cases h with
  | bCondTaken _ holds => exact .inl ⟨holds, rfl⟩
  | bCondNotTaken _ fails => exact .inr ⟨fails, rfl⟩

/-- CBZ: either the register is zero and the outcome is that of `cbzTaken`, with the PC at
the address of the instruction plus the offset, or it is not zero and the outcome is that
of `cbzNotTaken`, with the PC advanced by 4. -/
theorem ExecRel.cbz_inv (h : ExecRel (.compareBranch w .cbz rt imm19) m o) :
    ((m.core.readX w rt).toNat = 0 ∧ o =
        .retired ⟨m.core.setPC (m.core.pc + Spec.branchOffset imm19), m.memory⟩) ∨
      ((m.core.readX w rt).toNat ≠ 0 ∧ o =
        .retired ⟨m.core.setPC (m.core.pc + 4), m.memory⟩) := by
  cases h with
  | cbzTaken _ _ _ zero => exact .inl ⟨zero, rfl⟩
  | cbzNotTaken _ _ _ nonzero => exact .inr ⟨nonzero, rfl⟩

/-- CBNZ: either the register is not zero and the outcome is that of `cbnzTaken`, or it is
zero and the outcome is that of `cbnzNotTaken`. -/
theorem ExecRel.cbnz_inv (h : ExecRel (.compareBranch w .cbnz rt imm19) m o) :
    ((m.core.readX w rt).toNat ≠ 0 ∧ o =
        .retired ⟨m.core.setPC (m.core.pc + Spec.branchOffset imm19), m.memory⟩) ∨
      ((m.core.readX w rt).toNat = 0 ∧ o =
        .retired ⟨m.core.setPC (m.core.pc + 4), m.memory⟩) := by
  cases h with
  | cbnzTaken _ _ _ nonzero => exact .inl ⟨nonzero, rfl⟩
  | cbnzNotTaken _ _ _ zero => exact .inr ⟨zero, rfl⟩

/-- MOVZ: the only outcome the rules allow is the one of the rule `movz`. -/
theorem ExecRel.movz_inv (h : ExecRel (.moveWide w .movz rd imm16 hw) m o) :
    o = .retired ⟨(m.core.writeX w rd (Spec.moveWideValue w imm16 hw)).setPC (m.core.pc + 4),
      m.memory⟩ := by
  cases h; rfl

/-- NOP: the only outcome the rules allow is the one of the rule `nop`. -/
theorem ExecRel.nop_inv (h : ExecRel .nop m o) :
    o = .retired ⟨m.core.setPC (m.core.pc + 4), m.memory⟩ := by
  cases h; rfl

/-- LDRB with an unsigned offset: either the byte at the base plus `imm12` is loaded and
the outcome is that of `ldrbOffset`, or the load fails and the outcome is `dataFault`. -/
theorem ExecRel.ldrb_offset_inv
    (h : ExecRel (.loadStoreImm .ldrb rt rn (.unsignedOffset imm12)) m o) :
    (∃ byte, loadByte m.memory (m.core.readXSP .w64 rn + BitVec.ofNat 64 imm12.toNat) =
        some byte ∧ o = .retired
          ⟨(m.core.writeX .w32 rt (BitVec.ofNat 32 byte.toNat)).setPC (m.core.pc + 4),
            m.memory⟩) ∨
      (loadByte m.memory (m.core.readXSP .w64 rn + BitVec.ofNat 64 imm12.toNat) = none ∧
        o = .dataFault) := by
  cases h with
  | ldrbOffset _ _ _ loaded => exact .inl ⟨_, loaded, rfl⟩
  | ldrbOffsetFault _ _ _ failed => exact .inr ⟨failed, rfl⟩

/-- LDRB with pre-index: either the byte at the base plus `imm9` is loaded and the outcome
is that of `ldrbPre`, with that address written back, or the load fails and the outcome is
`dataFault`. -/
theorem ExecRel.ldrb_pre_inv (h : ExecRel (.loadStoreImm .ldrb rt rn (.preIndex imm9)) m o) :
    (∃ byte, loadByte m.memory (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt) =
        some byte ∧ o = .retired
          ⟨((m.core.writeX .w32 rt (BitVec.ofNat 32 byte.toNat)).writeXSP .w64 rn
            (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
            m.memory⟩) ∨
      (loadByte m.memory (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt) = none ∧
        o = .dataFault) := by
  cases h with
  | ldrbPre _ _ _ loaded => exact .inl ⟨_, loaded, rfl⟩
  | ldrbPreFault _ _ _ failed => exact .inr ⟨failed, rfl⟩

/-- LDRB with post-index: either the byte at the base is loaded and the outcome is that of
`ldrbPost`, with the base plus `imm9` written back, or the load fails and the outcome is
`dataFault`. -/
theorem ExecRel.ldrb_post_inv (h : ExecRel (.loadStoreImm .ldrb rt rn (.postIndex imm9)) m o) :
    (∃ byte, loadByte m.memory (m.core.readXSP .w64 rn) = some byte ∧ o = .retired
          ⟨((m.core.writeX .w32 rt (BitVec.ofNat 32 byte.toNat)).writeXSP .w64 rn
            (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
            m.memory⟩) ∨
      (loadByte m.memory (m.core.readXSP .w64 rn) = none ∧ o = .dataFault) := by
  cases h with
  | ldrbPost _ _ _ loaded => exact .inl ⟨_, loaded, rfl⟩
  | ldrbPostFault _ _ _ failed => exact .inr ⟨failed, rfl⟩

/-- BRK: the only outcome the rules allow is `trapped` with the immediate of the
instruction. No rule lets a BRK retire. -/
theorem ExecRel.brk_inv (h : ExecRel (.brk imm16) m o) : o = .trapped imm16 := by
  cases h; rfl

/-- ADD (immediate): the only outcome the rules allow is the one of the rule `addImm`. -/
theorem ExecRel.addImm_inv (h : ExecRel (.addSubImm w .add rd rn imm12 shift12) m o) :
    o = .retired ⟨(m.core.writeXSP w rd (Spec.addWithCarry (m.core.readXSP w rn)
      (Spec.addSubImmValue w imm12 shift12) false).1).setPC (m.core.pc + 4), m.memory⟩ := by
  cases h; rfl

/-- LDR with an unsigned offset: the rules allow the outcome of `ldrOffset` with the value
that the load gives, or `dataFault` if the load fails. The address is the base plus the
byte count times `imm12`. -/
theorem ExecRel.ldr_offset_inv
    (h : ExecRel (.loadStoreImm (.ldr w) rt rn (.unsignedOffset imm12)) m o) :
    (∃ value : BitVec (8 * (w.bits / 8)), load m.memory
        (m.core.readXSP .w64 rn + BitVec.ofNat 64 (w.bits / 8 * imm12.toNat)) (w.bits / 8) =
          some value ∧ o = .retired
            ⟨(m.core.writeX w rt (BitVec.ofNat w.bits value.toNat)).setPC (m.core.pc + 4),
              m.memory⟩) ∨
      (load m.memory
        (m.core.readXSP .w64 rn + BitVec.ofNat 64 (w.bits / 8 * imm12.toNat)) (w.bits / 8) =
          none ∧ o = .dataFault) := by
  cases h with
  | ldrOffset _ _ _ _ loaded => exact .inl ⟨_, loaded, rfl⟩
  | ldrOffsetFault _ _ _ _ failed => exact .inr ⟨failed, rfl⟩

/-- LDR with pre-index: the rules allow the outcome of `ldrPre` with the value that the load
at the base plus `imm9` gives, or `dataFault` if that load fails. -/
theorem ExecRel.ldr_pre_inv (h : ExecRel (.loadStoreImm (.ldr w) rt rn (.preIndex imm9)) m o) :
    (∃ value : BitVec (8 * (w.bits / 8)), load m.memory
        (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt) (w.bits / 8) = some value ∧
          o = .retired
            ⟨((m.core.writeX w rt (BitVec.ofNat w.bits value.toNat)).writeXSP .w64 rn
              (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
              m.memory⟩) ∨
      (load m.memory (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt) (w.bits / 8) = none ∧
        o = .dataFault) := by
  cases h with
  | ldrPre _ _ _ _ loaded => exact .inl ⟨_, loaded, rfl⟩
  | ldrPreFault _ _ _ _ failed => exact .inr ⟨failed, rfl⟩

/-- LDR with post-index: the rules allow the outcome of `ldrPost` with the value that the
load at the base gives, or `dataFault` if that load fails. -/
theorem ExecRel.ldr_post_inv (h : ExecRel (.loadStoreImm (.ldr w) rt rn (.postIndex imm9)) m o) :
    (∃ value : BitVec (8 * (w.bits / 8)), load m.memory (m.core.readXSP .w64 rn) (w.bits / 8) =
        some value ∧ o = .retired
          ⟨((m.core.writeX w rt (BitVec.ofNat w.bits value.toNat)).writeXSP .w64 rn
            (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
            m.memory⟩) ∨
      (load m.memory (m.core.readXSP .w64 rn) (w.bits / 8) = none ∧ o = .dataFault) := by
  cases h with
  | ldrPost _ _ _ _ loaded => exact .inl ⟨_, loaded, rfl⟩
  | ldrPostFault _ _ _ _ failed => exact .inr ⟨failed, rfl⟩

/-- STR with an unsigned offset: the rules allow the outcome of `strOffset` with the memory
that the store gives, or `dataFault` if the store fails. The registers of a retired
outcome are those before, with the PC advanced. -/
theorem ExecRel.str_offset_inv
    (h : ExecRel (.loadStoreImm (.str w) rt rn (.unsignedOffset imm12)) m o) :
    (∃ memory', store m.memory
        (m.core.readXSP .w64 rn + BitVec.ofNat 64 (w.bits / 8 * imm12.toNat)) (w.bits / 8)
        (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) = some memory' ∧
          o = .retired ⟨m.core.setPC (m.core.pc + 4), memory'⟩) ∨
      (store m.memory
        (m.core.readXSP .w64 rn + BitVec.ofNat 64 (w.bits / 8 * imm12.toNat)) (w.bits / 8)
        (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) = none ∧
          o = .dataFault) := by
  cases h with
  | strOffset _ _ _ _ stored => exact .inl ⟨_, stored, rfl⟩
  | strOffsetFault _ _ _ _ failed => exact .inr ⟨failed, rfl⟩

/-- STR with pre-index: the rules allow the outcome of `strPre` with the memory that the
store at the base plus `imm9` gives, or `dataFault` if that store fails. -/
theorem ExecRel.str_pre_inv (h : ExecRel (.loadStoreImm (.str w) rt rn (.preIndex imm9)) m o) :
    (∃ memory', store m.memory (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)
        (w.bits / 8) (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) =
          some memory' ∧ o = .retired
            ⟨(m.core.writeXSP .w64 rn
              (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
              memory'⟩) ∨
      (store m.memory (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt) (w.bits / 8)
        (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) = none ∧
          o = .dataFault) := by
  cases h with
  | strPre _ _ _ _ stored => exact .inl ⟨_, stored, rfl⟩
  | strPreFault _ _ _ _ failed => exact .inr ⟨failed, rfl⟩

/-- STR with post-index: the rules allow the outcome of `strPost` with the memory that the
store at the base gives, or `dataFault` if that store fails. -/
theorem ExecRel.str_post_inv (h : ExecRel (.loadStoreImm (.str w) rt rn (.postIndex imm9)) m o) :
    (∃ memory', store m.memory (m.core.readXSP .w64 rn) (w.bits / 8)
        (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) = some memory' ∧
          o = .retired
            ⟨(m.core.writeXSP .w64 rn
              (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
              memory'⟩) ∨
      (store m.memory (m.core.readXSP .w64 rn) (w.bits / 8)
        (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) = none ∧
          o = .dataFault) := by
  cases h with
  | strPost _ _ _ _ stored => exact .inl ⟨_, stored, rfl⟩
  | strPostFault _ _ _ _ failed => exact .inr ⟨failed, rfl⟩

/-- `dataFault` comes only from a load or a store whose access fails: if the rules allow
`dataFault` for an instruction, it is an LDRB, LDR or STR, and its access at the address of
its form fails (`LoadStoreOp.AccessFails`): the read of one byte for LDRB, the read of
`w.bits / 8` bytes for LDR, the write of the `w.bits / 8` bytes of `rt` for STR. The
address is the base for post-index and the base plus the offset otherwise, with the offset
as a number (`Spec.accessAddress`, `Spec.indexOffset`). No other instruction of the slice
gives `dataFault`. -/
theorem ExecRel.dataFault_inv (h : ExecRel instr m .dataFault) :
    ∃ op rt rn index, instr = .loadStoreImm op rt rn index ∧ op.AccessFails m rt rn index :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_dataFault_inv h

/-- For a load or a store, the rules allow `dataFault` exactly when its access fails. The
right-hand side is a fact about the memory and the registers of `m`, so this is the form
to decide whether an LDRB, LDR or STR faults. -/
theorem ExecRel.dataFault_iff {op : LoadStoreOp} {index : IndexMode} :
    ExecRel (.loadStoreImm op rt rn index) m .dataFault ↔ op.AccessFails m rt rn index :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_dataFault_iff

/-- `trapped` comes only from a BRK, with its own immediate: if the rules allow
`trapped imm` for an instruction, the instruction is `BRK #imm`. The one rule that ends in
`trapped` is `brk`. -/
theorem ExecRel.trapped_inv {imm : BitVec 16} (h : ExecRel instr m (.trapped imm)) :
    instr = .brk imm :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_trapped_inv h

/-- No rule of `ExecRel` gives `unsupported`: that outcome is for a whole step (the rules
`decodeRejects`, `lastAddress` and `spMisaligned` of `Step`). -/
theorem ExecRel.ne_unsupported (h : ExecRel instr m o) (word : BitVec 32) :
    o ≠ .unsupported word := by
  cases h <;> exact nofun

end Inversion

/-! ## A whole step: agreement with the runner -/

/-- If the rules allow the outcome `o` for a step in the state `m`, the runner gives `o`. -/
theorem Step.step_eq {m : MState} {o : Outcome} (h : Step m o) : m.step = o :=
  Silmaril.Proofs.Machine.AArch64.Rel.step_eq_of_step h

/-- The rules allow the outcome of the runner, in every state. So the rules allow at least
one outcome everywhere. -/
theorem Step.of_step (m : MState) : Step m m.step :=
  Silmaril.Proofs.Machine.AArch64.Rel.step_step m

/-- The rules for a whole step and the runner agree: the rules allow the outcome `o` for a
step in the state `m` exactly when `MState.step` gives `o`. This covers the guard for a
load or a store through a misaligned stack pointer, which the rules state as `mod 16` and the runner
tests on bits 3:0. Both sides use the same `fetch`, `decode`, `lastInstrAddress` and
`Instr.checksSPAlignment`, so this does not check those four, and it says nothing about
hardware (module documentation). -/
theorem Step.iff_step {m : MState} {o : Outcome} : Step m o ↔ m.step = o :=
  ⟨Step.step_eq, fun h => h ▸ Step.of_step m⟩

/-- The rules allow at most one outcome for a step in a state. Two rules can apply to the
same state, `decodeRejects` and `lastAddress`, or `lastAddress` and `spMisaligned`; they
then give the same outcome. The proof goes through the runner (`Step.step_eq`), as that of
`ExecRel.unique` does. -/
theorem Step.unique {m : MState} {o₁ o₂ : Outcome} (h₁ : Step m o₁) (h₂ : Step m o₂) :
    o₁ = o₂ :=
  h₁.step_eq.symm.trans h₂.step_eq

/-! ## A whole step: the rules read backwards

Proved from the rules, by cases; `MState.step` and `Instr.exec` are not used. -/

section StepInversion

variable {m next : MState} {o : Outcome} {word : BitVec 32} {instr : Instr}

/-- If the fetch at the PC fails, the only outcome the rules allow is `fetchFault`. -/
theorem Step.eq_fetchFault_of_fetch_none (failed : fetch m.memory m.core.pc = none)
    (h : Step m o) : o = .fetchFault :=
  Silmaril.Proofs.Machine.AArch64.Rel.eq_fetchFault_of_fetch_none failed h

/-- If the fetched word does not decode, the only outcome the rules allow is `unsupported`
with that word. -/
theorem Step.eq_unsupported_of_decode_none (fetched : fetch m.memory m.core.pc = some word)
    (rejected : decode word = none) (h : Step m o) : o = .unsupported word :=
  Silmaril.Proofs.Machine.AArch64.Rel.eq_unsupported_of_decode_none fetched rejected h

/-- If a word is fetched at `lastInstrAddress`, the only outcome the rules allow is
`unsupported` with that word, whether or not the word decodes. -/
theorem Step.eq_unsupported_of_last_address (fetched : fetch m.memory m.core.pc = some word)
    (last : m.core.pc = lastInstrAddress) (h : Step m o) : o = .unsupported word :=
  Silmaril.Proofs.Machine.AArch64.Rel.eq_unsupported_of_last_address fetched last h

/-- If the fetched word decodes to an instruction that calls `CheckSPAlignment()` (a load
or a store whose base register is 31) and the stack pointer is not a multiple of 16, the
only outcome the rules allow is `unsupported` with that word, whatever the PC is and
whether or not the bytes could be read or written. -/
theorem Step.eq_unsupported_of_sp_misaligned (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some instr) (checks : instr.checksSPAlignment = true)
    (misaligned : m.core.sp.toNat % 16 ≠ 0) (h : Step m o) : o = .unsupported word :=
  Silmaril.Proofs.Machine.AArch64.Rel.eq_unsupported_of_sp_misaligned fetched decoded checks
    misaligned h

/-- If the fetched word decodes to `instr`, the PC is not `lastInstrAddress`, and the stack
pointer is a multiple of 16 if `instr` calls `CheckSPAlignment()`, every outcome the rules
allow for the step is an outcome that `ExecRel` allows for `instr`.

Without the hypothesis `spAligned` the statement is false: for a load or a store through a
misaligned stack pointer the rule `spMisaligned` gives `unsupported`, which no rule of
`ExecRel` gives (`ExecRel.ne_unsupported`). For an instruction that is not such a load or
store the hypothesis holds with no proof: `nofun`. -/
theorem Step.execRel_of_fetch_decode (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some instr) (notLast : m.core.pc ≠ lastInstrAddress)
    (spAligned : instr.checksSPAlignment = true → m.core.sp.toNat % 16 = 0)
    (h : Step m o) : ExecRel instr m o :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_of_fetch_decode fetched decoded notLast
    spAligned h

/-- A step that retires was made by the rule `executes`: a word was fetched, it decoded to
an instruction, the PC was not `lastInstrAddress`, the stack pointer was a multiple of 16
if the instruction calls `CheckSPAlignment()`, and `ExecRel` allows the outcome for that
instruction. The other four rules end in `fetchFault` or `unsupported`. -/
theorem Step.retired_inv (h : Step m (.retired next)) :
    ∃ word instr, fetch m.memory m.core.pc = some word ∧ decode word = some instr ∧
      m.core.pc ≠ lastInstrAddress ∧
      (instr.checksSPAlignment = true → m.core.sp.toNat % 16 = 0) ∧
      ExecRel instr m (.retired next) := by
  cases h with
  | executes fetched decoded notLast rule spAligned =>
    exact ⟨_, _, fetched, decoded, notLast, spAligned, rule⟩

/-- If a step retires and the fetched word decodes to `instr`, then `ExecRel` allows the
outcome for `instr`. There is no premise about `lastInstrAddress` or about the stack
pointer: a step that retires is not at that address, and is not a load or a store through
a misaligned stack pointer. -/
theorem Step.execRel_of_retired (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some instr) (h : Step m (.retired next)) :
    ExecRel instr m (.retired next) :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_of_step_retired fetched decoded h

/-- A step that ends in `dataFault` was made by the rule `executes` on a load or a store
whose access failed: a word was fetched, it decoded to an LDRB, LDR or STR, the PC was not
`lastInstrAddress`, the stack pointer was a multiple of 16 if it is the base (`rn = 31`),
and the access at the address of the form failed (`LoadStoreOp.AccessFails`). So a load or
a store through a misaligned stack pointer never ends in `dataFault`, and no other
instruction of the slice does. -/
theorem Step.dataFault_inv (h : Step m .dataFault) :
    ∃ word op rt rn index, fetch m.memory m.core.pc = some word ∧
      decode word = some (.loadStoreImm op rt rn index) ∧ m.core.pc ≠ lastInstrAddress ∧
      (rn = 31#5 → m.core.sp.toNat % 16 = 0) ∧ op.AccessFails m rt rn index :=
  Silmaril.Proofs.Machine.AArch64.Rel.step_dataFault_inv h

/-- A step that ends in `trapped imm` was made by the rule `executes` on a BRK: a word was
fetched, it decoded to `BRK #imm`, and the PC was not `lastInstrAddress`. So no other
instruction of the slice traps, and a BRK at `lastInstrAddress` does not (it is
`unsupported`). The immediate in the outcome is that of the word: by `decode_eq_brk_iff` of
`Silmaril.Machine.AArch64.Decode.Thms`, a word that decodes to `BRK #imm` is the word with
`imm` in bits 20:5 and the fixed bits of BRK. There is no condition on the stack pointer:
BRK does not use it. -/
theorem Step.trapped_inv {imm : BitVec 16} (h : Step m (.trapped imm)) :
    ∃ word, fetch m.memory m.core.pc = some word ∧ decode word = some (.brk imm) ∧
      m.core.pc ≠ lastInstrAddress :=
  Silmaril.Proofs.Machine.AArch64.Rel.step_trapped_inv h

end StepInversion

/-! ## What the rules give

Facts about the state after an instruction, about when a load or a store ends in
`dataFault`, and about the memory, first for one decoded instruction and then for a whole
step. Those about `ExecRel` and `Step` are proved from the rules, by cases, without the
runner. `Step.ldrb_high` and `Step.ldr_w32_high` also use `decode_loadStoreImm_wellFormed`
to rule out writeback with `rt = rn ≠ 31`. The last three statements of the section,
`MState.step_addSub_w32_high`, `MState.step_eq_dataFault_iff` and `MState.step_eq_trapped_iff`,
are about the runner.

The facts about what a register holds come from Arm's register accessor `X{}`,
`shared_pseudocode.xml:20846-20868`. Its setter writes `_R[[n]] = ZeroExtend{64}(value);`,
and only `if n != 31`; its getter has `return Zeros{rw};` for register 31. Those about ADD
(immediate) come from the lines of its page that choose the stack pointer for register 31
(`add_addsub_imm.xml:188`, `:194-198`). Those about `dataFault`
(`ExecRel.eq_dataFault_of_accessFails`, `ExecRel.ldr_zr_fault`) and about the memory
(`ExecRel.str_memory`, `ExecRel.memory_unchanged`) come from the premises of the rules for
LDR and STR: the access of the Operation section, `Mem{datasize}`, at the address of the
form (`ldr_imm_gen.xml:395`, `str_imm_gen.xml:395`). -/

section Corollaries

variable {m next : MState} {o : Outcome} {word : BitVec 32} {w : Width} {op : AddSubOp}
  {sel : CondSelOp} {lop : LogicalShiftedOp} {mop : MoveWideOp}
  {setFlags : Bool} {rd rn rm rt : Reg} {shift : ShiftType} {amount : BitVec 6}
  {cond : BitVec 4} {imm19 : BitVec 19} {imm16 : BitVec 16} {hw : BitVec 2}
  {imm12 : BitVec 12} {index : IndexMode} {aop : AddSubImmOp} {shift12 : Bool}
  {instr : Instr}

/-- After a 32-bit ADD, ADDS, SUB or SUBS (shifted register), bits 63:32 of the destination
register are zero, whatever they were before. "When the data size is 32 bits, the lower 32
bits of the register are used and the upper 32 bits are ignored on a read and cleared to
zero on a write." (Arm ARM C1.2.6.1, p. C1-351.) With register 31 as the destination
nothing is written, and the read of register 31 is zero. -/
theorem ExecRel.addSub_w32_high
    (h : ExecRel (.addSubShifted .w32 op setFlags rd rn rm shift amount) m (.retired next)) :
    (next.core.readX .w64 rd).extractLsb' 32 32 = 0#32 := by
  cases h <;> exact State.writeX_w32_high _ _ _

/-- After a 32-bit CSEL or CSINV, bits 63:32 of the destination register are zero, whichever
branch was taken: the upper 32 bits are "cleared to zero on a write" (Arm ARM C1.2.6.1,
p. C1-351). -/
theorem ExecRel.condSelect_w32_high
    (h : ExecRel (.condSelect .w32 sel rd rn rm cond) m (.retired next)) :
    (next.core.readX .w64 rd).extractLsb' 32 32 = 0#32 := by
  cases h <;> exact State.writeX_w32_high _ _ _

/-- ADD, ADDS, SUB or SUBS (shifted register) with register 31 as the destination: the
registers X0 to X30, the stack pointer and the memory stay as they were. Here "register
number 31 accesses the zero register which reads as zero and ignores writes" (Arm ARM
B1.2.3, p. B1-209); it is not the stack pointer.

With `op = .sub` and `setFlags = true` this is CMP. The flags and the PC are not in the
conclusion: the PC changes, and with `setFlags = true` the flags are written. -/
theorem ExecRel.addSub_zr_dest
    (h : ExecRel (.addSubShifted w op setFlags 31#5 rn rm shift amount) m (.retired next)) :
    next.core.regs = m.core.regs ∧ next.core.sp = m.core.sp ∧ next.memory = m.memory := by
  cases h <;> simp

/-- CSEL or CSINV with register 31 as the destination: the registers X0 to X30, the stack
pointer and the memory stay as they were. Register 31 is the zero register, which "ignores
writes" (Arm ARM B1.2.3, p. B1-209). The PC is not in the conclusion: it changes. The
flags are not in it either; a select does not write them. -/
theorem ExecRel.condSelect_zr_dest
    (h : ExecRel (.condSelect w sel 31#5 rn rm cond) m (.retired next)) :
    next.core.regs = m.core.regs ∧ next.core.sp = m.core.sp ∧ next.memory = m.memory := by
  cases h <;> simp

/-- CSINV with register 31 as the second operand, when the condition does not hold: the
destination is all ones at the data size. The else branch writes `NOT X{datasize}(m)`
(`csinv.xml:258-265`), and register 31 "reads as zero" (Arm ARM B1.2.3, p. B1-209).

`rd ≠ 31#5` is needed: with register 31 as the destination nothing is written, and the
read of the destination is zero. -/
theorem ExecRel.csinv_zr_else (fails : Spec.condHolds cond m.core.nzcv = false)
    (notZr : rd ≠ 31#5)
    (h : ExecRel (.condSelect w .csinv rd rn 31#5 cond) m (.retired next)) :
    next.core.readX w rd = BitVec.allOnes w.bits := by
  cases h with
  | csinvHolds _ _ _ _ holds => exact absurd (holds.symm.trans fails) (by decide)
  | csinvElse => simp [notZr]

/-- After a 32-bit ORR (shifted register), bits 63:32 of the destination register are zero,
whatever they were before: the upper 32 bits are "cleared to zero on a write" (Arm ARM
C1.2.6.1, p. C1-351). With register 31 as the destination nothing is written, and the read
of register 31 is zero. MOV (register) at 32 bits is such an instruction. -/
theorem ExecRel.logicalShifted_w32_high
    (h : ExecRel (.logicalShifted .w32 lop rd rn rm shift amount) m (.retired next)) :
    (next.core.readX .w64 rd).extractLsb' 32 32 = 0#32 := by
  cases h; exact State.writeX_w32_high _ _ _

/-- ORR (shifted register) with register 31 as the destination: the registers X0 to X30,
the stack pointer and the memory stay as they were. Register 31 is the zero register,
which "ignores writes" (Arm ARM B1.2.3, p. B1-209); it is not the stack pointer. The PC is
not in the conclusion: it changes. The flags are not in it either; ORR does not write
them. -/
theorem ExecRel.logicalShifted_zr_dest
    (h : ExecRel (.logicalShifted w lop 31#5 rn rm shift amount) m (.retired next)) :
    next.core.regs = m.core.regs ∧ next.core.sp = m.core.sp ∧ next.memory = m.memory := by
  cases h; simp

/-- B.cond changes the PC and nothing else, whether or not the branch is taken: the state
after it is the state before it with the PC set, and the memory is the same. So no
register, no flag and no memory is written (`b_cond.xml:167-172`: neither branch of the
Operation section writes one). The conclusion does not say which PC; `ExecRel.bCond_inv`
does. -/
theorem ExecRel.bCond_pc_only (h : ExecRel (.bCond cond imm19) m (.retired next)) :
    next.core = m.core.setPC next.core.pc ∧ next.memory = m.memory := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- CBZ and CBNZ change the PC and nothing else, whether or not the branch is taken: the
state after one is the state before it with the PC set, and the memory is the same. So no
register, no flag and no memory is written (`cbz.xml:119-125`, `cbnz.xml:119-125`; "This
instruction does not affect condition flags", `cbz.xml:19`). The conclusion does not say
which PC; `ExecRel.cbz_inv` and `ExecRel.cbnz_inv` do. -/
theorem ExecRel.compareBranch_pc_only {op : CompareBranchOp}
    (h : ExecRel (.compareBranch w op rt imm19) m (.retired next)) :
    next.core = m.core.setPC next.core.pc ∧ next.memory = m.memory := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- NOP advances the PC by 4 and changes nothing else: "This instruction does nothing,
other than advance the value of the program counter by 4." (`nop.xml:13-14`.) -/
theorem ExecRel.nop_pc_only (h : ExecRel .nop m (.retired next)) :
    next.core = m.core.setPC (m.core.pc + 4) ∧ next.memory = m.memory := by
  cases h; exact ⟨rfl, rfl⟩

/-- MOVZ leaves the memory, the flags and the stack pointer as they were
(`movz.xml:151-155`: the Operation section writes one register and nothing else). -/
theorem ExecRel.moveWide_frame (h : ExecRel (.moveWide w mop rd imm16 hw) m (.retired next)) :
    next.memory = m.memory ∧ next.core.nzcv = m.core.nzcv ∧ next.core.sp = m.core.sp := by
  cases h; simp

/-- After a 32-bit MOVZ, bits 63:32 of the destination register are zero, whatever they
were before: the upper 32 bits are "cleared to zero on a write" (Arm ARM C1.2.6.1,
p. C1-351). With register 31 as the destination nothing is written, and the read of
register 31 is zero. -/
theorem ExecRel.moveWide_w32_high
    (h : ExecRel (.moveWide .w32 mop rd imm16 hw) m (.retired next)) :
    (next.core.readX .w64 rd).extractLsb' 32 32 = 0#32 := by
  cases h; exact State.writeX_w32_high _ _ _

/-- MOVZ with register 31 as the destination changes the PC only: register 31 is the zero
register, which "ignores writes" (Arm ARM B1.2.3, p. B1-209); it is not the stack
pointer. -/
theorem ExecRel.moveWide_zr_dest
    (h : ExecRel (.moveWide w mop 31#5 imm16 hw) m (.retired next)) :
    next.core = m.core.setPC (m.core.pc + 4) ∧ next.memory = m.memory := by
  cases h; simp

/-- LDRB changes neither the memory nor the flags, in any of its three forms. The
registers and the stack pointer are not in the conclusion: the target is written, and with
writeback the base. -/
theorem ExecRel.ldrb_frame (h : ExecRel (.loadStoreImm .ldrb rt rn index) m (.retired next)) :
    next.memory = m.memory ∧ next.core.nzcv = m.core.nzcv := by
  generalize ho : Outcome.retired next = o at h
  cases h <;> cases ho <;> simp

/-- After LDRB, bits 63:8 of the target register are zero: the byte is zero-extended
(`X{32}(t) = ZeroExtend{32}(data)`, `ldrb_imm.xml:321`), and the 32-bit write clears bits
63:32 (Arm ARM C1.2.6.1, p. C1-351). With register 31 as the target the read is zero.

The hypothesis `ok` allows an unsigned offset (no writeback, as in `LDRB W1, [X1]`),
distinct target and base registers, or register 31 as the target. It excludes writeback
with `rt = rn ≠ 31`, where the base, written second, replaces the byte. The decoder
excludes this case (`decode_loadStoreImm_wellFormed`), so `Step.ldrb_high` needs no
such hypothesis. -/
theorem ExecRel.ldrb_high
    (ok : (∃ imm12, index = .unsignedOffset imm12) ∨ rt ≠ rn ∨ rt = 31#5)
    (h : ExecRel (.loadStoreImm .ldrb rt rn index) m (.retired next)) :
    (next.core.readX .w64 rt).extractLsb' 8 56 = 0#56 :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_ldrb_high ok h

/-- A load into register 31 whose byte cannot be read still ends in `dataFault`: the read
(`ldrb_imm.xml:320`) comes before the register write (`:321`), and it is done whatever the
target is. A model that dropped the load because its result is discarded would retire. -/
theorem ExecRel.ldrb_zr_fault
    (failed : loadByte m.memory (m.core.readXSP .w64 rn + BitVec.ofNat 64 imm12.toNat) = none)
    (h : ExecRel (.loadStoreImm .ldrb 31#5 rn (.unsignedOffset imm12)) m o) : o = .dataFault := by
  rcases h.ldrb_offset_inv with ⟨_, loaded, _⟩ | ⟨_, rfl⟩
  · exact nomatch failed.symm.trans loaded
  · rfl

/-- ADD (immediate) changes neither the memory nor the flags, and advances the PC by 4: the
page keeps the result of `AddWithCarry` and drops its flags, `(result, -)`
(`add_addsub_imm.xml:192`). The registers and the stack pointer are not in the conclusion:
the destination is written. -/
theorem ExecRel.addImm_frame
    (h : ExecRel (.addSubImm w aop rd rn imm12 shift12) m (.retired next)) :
    next.memory = m.memory ∧ next.core.nzcv = m.core.nzcv ∧ next.core.pc = m.core.pc + 4 := by
  cases h; simp

/-- ADD (immediate) with register 31 as the destination writes the stack pointer:
`if d == 31 then SP{64}() = ZeroExtend{64}(result)` (`add_addsub_imm.xml:194-195`). No X
register changes, and every read with `X{}` gives what it gave before; the stack pointer is
the result zero-extended to 64 bits. A model that took 31 for the zero register here would
leave the stack pointer as it was. -/
theorem ExecRel.addImm_sp_dest
    (h : ExecRel (.addSubImm w .add 31#5 rn imm12 shift12) m (.retired next)) :
    next.core.regs = m.core.regs ∧ (∀ r, next.core.readX .w64 r = m.core.readX .w64 r) ∧
      next.core.sp = (Spec.addWithCarry (m.core.readXSP w rn)
        (Spec.addSubImmValue w imm12 shift12) false).1.setWidth 64 := by
  cases h
  refine ⟨by simp, fun r => by simp, by simp [State.writeSP]⟩

/-- ADD (immediate) with a destination other than register 31 leaves the stack pointer as
it was: the write is `X{datasize}(d) = result` (`add_addsub_imm.xml:196-197`). -/
theorem ExecRel.addImm_x_dest (notSP : rd ≠ 31#5)
    (h : ExecRel (.addSubImm w aop rd rn imm12 shift12) m (.retired next)) :
    next.core.sp = m.core.sp := by
  cases h; simp [notSP]

/-- ADD (immediate) with register 31 as the source reads the stack pointer:
`if n == 31 then SP{datasize}()` (`add_addsub_imm.xml:188`). The first operand is
`readSP w`, the stack pointer at the data size, not zero. -/
theorem ExecRel.addImm_sp_source (h : ExecRel (.addSubImm w .add rd 31#5 imm12 shift12) m o) :
    o = .retired ⟨(m.core.writeXSP w rd (Spec.addWithCarry (m.core.readSP w)
      (Spec.addSubImmValue w imm12 shift12) false).1).setPC (m.core.pc + 4), m.memory⟩ := by
  cases h; simp

/-- After a 32-bit ADD (immediate), bits 63:32 of the destination are zero, also when the
destination is the stack pointer: `SP{64}() = ZeroExtend{64}(result)`
(`add_addsub_imm.xml:195`), and for a register the 32-bit write of `X{}` (Arm ARM C1.2.6.1,
p. C1-351). The destination is read here with 31 as the stack pointer. -/
theorem ExecRel.addImm_w32_high
    (h : ExecRel (.addSubImm .w32 aop rd rn imm12 shift12) m (.retired next)) :
    (next.core.readXSP .w64 rd).extractLsb' 32 32 = 0#32 :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_addImm_w32_high h

/-- LDR changes neither the memory nor the flags, in any of its three forms and at both
data sizes. The registers and the stack pointer are not in the conclusion: the target is
written, and with writeback the base. -/
theorem ExecRel.ldr_frame (h : ExecRel (.loadStoreImm (.ldr w) rt rn index) m (.retired next)) :
    next.memory = m.memory ∧ next.core.nzcv = m.core.nzcv := by
  generalize ho : Outcome.retired next = o at h
  cases h <;> cases ho <;> simp

/-- After a 32-bit LDR, bits 63:32 of the target register are zero: the value is written
with `X{regsize}(t) = ZeroExtend{regsize}(data)` at `regsize = 32` (`ldr_imm_gen.xml:396`,
`:359`), and the 32-bit write clears bits 63:32 (Arm ARM C1.2.6.1, p. C1-351).

The hypothesis `ok` names the three cases in which this holds: the form has no writeback
(the unsigned offset; then `rt = rn` is allowed, as in `LDR W0, [X0]`); or the target is
not the base; or the target is register 31, whose read is zero. The one case it leaves out
is writeback with `rt = rn ≠ 31`: there the base, written second, replaces the value.
`decode` never gives such an instruction (`decode_loadStoreImm_wellFormed`), so
`Step.ldr_w32_high` has no such hypothesis. -/
theorem ExecRel.ldr_w32_high
    (ok : (∃ imm12, index = .unsignedOffset imm12) ∨ rt ≠ rn ∨ rt = 31#5)
    (h : ExecRel (.loadStoreImm (.ldr .w32) rt rn index) m (.retired next)) :
    (next.core.readX .w64 rt).extractLsb' 32 32 = 0#32 :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_ldr_w32_high ok h

/-- A load into register 31 whose bytes cannot be read still ends in `dataFault`: the read
(`ldr_imm_gen.xml:395`) comes before the register write (`:396`), and it is done whatever
the target is. A model that dropped the load because its result is discarded would
retire. -/
theorem ExecRel.ldr_zr_fault
    (failed : load m.memory
      (m.core.readXSP .w64 rn + BitVec.ofNat 64 (w.bits / 8 * imm12.toNat)) (w.bits / 8) = none)
    (h : ExecRel (.loadStoreImm (.ldr w) 31#5 rn (.unsignedOffset imm12)) m o) :
    o = .dataFault := by
  rcases h.ldr_offset_inv with ⟨_, loaded, _⟩ | ⟨_, rfl⟩
  · exact nomatch failed.symm.trans loaded
  · rfl

/-- If the access of a load or a store fails, the only outcome the rules allow is
`dataFault`: for LDRB, LDR and STR, in every form and with every register `rt`. So a load
or a store whose access fails does not retire. `dataFault` carries no state: nothing is
said here about the registers or the memory after the fault. -/
theorem ExecRel.eq_dataFault_of_accessFails {op : LoadStoreOp}
    (failed : op.AccessFails m rt rn index)
    (h : ExecRel (.loadStoreImm op rt rn index) m o) : o = .dataFault :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_eq_dataFault_of_accessFails failed h

/-- STR changes no flag, advances the PC by 4, and leaves every X register but its base as
it was, in each of its three forms. The memory is not in the conclusion: it is what STR
changes (`ExecRel.str_memory`). The register that is stored is only read. -/
theorem ExecRel.str_frame (h : ExecRel (.loadStoreImm (.str w) rt rn index) m (.retired next)) :
    next.core.nzcv = m.core.nzcv ∧ next.core.pc = m.core.pc + 4 ∧
      ∀ r, r ≠ rn → next.core.readX .w64 r = m.core.readX .w64 r :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_str_frame h

/-- STR with an unsigned offset changes the PC and the memory only: every register, the
stack pointer and the flags are as before. There is no writeback (`wback = FALSE`). -/
theorem ExecRel.str_offset_core
    (h : ExecRel (.loadStoreImm (.str w) rt rn (.unsignedOffset imm12)) m (.retired next)) :
    next.core = m.core.setPC (m.core.pc + 4) := by
  cases h; rfl

/-- The memory after a STR is the one that `store` gives: the `w.bits / 8` bytes of
register `rt`, read with 31 as the zero register, written at the address of the form
(`Spec.accessAddress`: the base for post-index, the base plus the offset otherwise), and
every other byte as before. So what the memory holds after a store follows from the
statements about `store` in `Silmaril.Machine.AArch64.Memory.Thms`. -/
theorem ExecRel.str_memory (h : ExecRel (.loadStoreImm (.str w) rt rn index) m (.retired next)) :
    store m.memory
      (Spec.accessAddress m rn (w.bits / 8) index) (w.bits / 8)
      (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) = some next.memory := by
  generalize ho : Outcome.retired next = o at h
  cases h <;> cases ho <;> assumption

/-- Every instruction but STR leaves the memory as it was when it retires. Only the three
rules `strOffset`, `strPre` and `strPost` have another memory in their outcome. -/
theorem ExecRel.memory_unchanged (h : ExecRel instr m (.retired next))
    (notStr : ∀ w rt rn index, instr ≠ .loadStoreImm (.str w) rt rn index) :
    next.memory = m.memory := by
  generalize ho : Outcome.retired next = o at h
  cases h <;> cases ho <;> first | rfl | exact absurd rfl (notStr _ _ _ _)

/-! ### The same for a whole step

Each takes a step that retires, the fetched word, and what the word decodes to. -/

/-- A step that executes a 32-bit ADD, ADDS, SUB or SUBS (shifted register) leaves bits
63:32 of the destination register zero (`ExecRel.addSub_w32_high`). -/
theorem Step.addSub_w32_high (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.addSubShifted .w32 op setFlags rd rn rm shift amount))
    (h : Step m (.retired next)) : (next.core.readX .w64 rd).extractLsb' 32 32 = 0#32 :=
  (Step.execRel_of_retired fetched decoded h).addSub_w32_high

/-- A step that executes a 32-bit CSEL or CSINV leaves bits 63:32 of the destination
register zero (`ExecRel.condSelect_w32_high`). -/
theorem Step.condSelect_w32_high (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.condSelect .w32 sel rd rn rm cond))
    (h : Step m (.retired next)) : (next.core.readX .w64 rd).extractLsb' 32 32 = 0#32 :=
  (Step.execRel_of_retired fetched decoded h).condSelect_w32_high

/-- A step that executes ADD, ADDS, SUB or SUBS (shifted register) with register 31 as the
destination leaves the registers, the stack pointer and the memory as they were
(`ExecRel.addSub_zr_dest`). CMP is such a step. The flags and the PC are not in the
conclusion. -/
theorem Step.addSub_zr_dest (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.addSubShifted w op setFlags 31#5 rn rm shift amount))
    (h : Step m (.retired next)) :
    next.core.regs = m.core.regs ∧ next.core.sp = m.core.sp ∧ next.memory = m.memory :=
  (Step.execRel_of_retired fetched decoded h).addSub_zr_dest

/-- A step that executes CSEL or CSINV with register 31 as the destination leaves the
registers, the stack pointer and the memory as they were (`ExecRel.condSelect_zr_dest`). -/
theorem Step.condSelect_zr_dest (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.condSelect w sel 31#5 rn rm cond))
    (h : Step m (.retired next)) :
    next.core.regs = m.core.regs ∧ next.core.sp = m.core.sp ∧ next.memory = m.memory :=
  (Step.execRel_of_retired fetched decoded h).condSelect_zr_dest

/-- A step that executes CSINV with register 31 as the second operand, when the condition
does not hold, leaves the destination all ones at the data size (`ExecRel.csinv_zr_else`).
`rd ≠ 31#5` is needed as there. -/
theorem Step.csinv_zr_else (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.condSelect w .csinv rd rn 31#5 cond))
    (fails : Spec.condHolds cond m.core.nzcv = false) (notZr : rd ≠ 31#5)
    (h : Step m (.retired next)) : next.core.readX w rd = BitVec.allOnes w.bits :=
  (Step.execRel_of_retired fetched decoded h).csinv_zr_else fails notZr

/-- A step that executes a 32-bit ORR (shifted register) leaves bits 63:32 of the
destination register zero (`ExecRel.logicalShifted_w32_high`). -/
theorem Step.logicalShifted_w32_high (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.logicalShifted .w32 lop rd rn rm shift amount))
    (h : Step m (.retired next)) : (next.core.readX .w64 rd).extractLsb' 32 32 = 0#32 :=
  (Step.execRel_of_retired fetched decoded h).logicalShifted_w32_high

/-- A step that executes ORR (shifted register) with register 31 as the destination leaves
the registers, the stack pointer and the memory as they were
(`ExecRel.logicalShifted_zr_dest`). The PC is not in the conclusion. -/
theorem Step.logicalShifted_zr_dest (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.logicalShifted w lop 31#5 rn rm shift amount))
    (h : Step m (.retired next)) :
    next.core.regs = m.core.regs ∧ next.core.sp = m.core.sp ∧ next.memory = m.memory :=
  (Step.execRel_of_retired fetched decoded h).logicalShifted_zr_dest

/-- A step that executes B.cond changes the PC and nothing else, whether or not the branch
is taken (`ExecRel.bCond_pc_only`). -/
theorem Step.bCond_pc_only (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.bCond cond imm19)) (h : Step m (.retired next)) :
    next.core = m.core.setPC next.core.pc ∧ next.memory = m.memory :=
  (Step.execRel_of_retired fetched decoded h).bCond_pc_only

/-- A step that executes CBZ or CBNZ changes the PC and nothing else, whether or not the
branch is taken (`ExecRel.compareBranch_pc_only`). -/
theorem Step.compareBranch_pc_only {op : CompareBranchOp}
    (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.compareBranch w op rt imm19)) (h : Step m (.retired next)) :
    next.core = m.core.setPC next.core.pc ∧ next.memory = m.memory :=
  (Step.execRel_of_retired fetched decoded h).compareBranch_pc_only

/-- A step that executes a 32-bit MOVZ leaves bits 63:32 of the destination register zero
(`ExecRel.moveWide_w32_high`). -/
theorem Step.moveWide_w32_high (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.moveWide .w32 mop rd imm16 hw))
    (h : Step m (.retired next)) : (next.core.readX .w64 rd).extractLsb' 32 32 = 0#32 :=
  (Step.execRel_of_retired fetched decoded h).moveWide_w32_high

/-- A step that executes LDRB changes neither the memory nor the flags
(`ExecRel.ldrb_frame`). -/
theorem Step.ldrb_frame (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.loadStoreImm .ldrb rt rn index))
    (h : Step m (.retired next)) : next.memory = m.memory ∧ next.core.nzcv = m.core.nzcv :=
  (Step.execRel_of_retired fetched decoded h).ldrb_frame

/-- Every step that retires at LDRB leaves bits 63:8 of the target register zero.
`decode_loadStoreImm_wellFormed` rules out writeback with `rt = rn ≠ 31`, so the hypothesis
of `ExecRel.ldrb_high` holds for every form and every register pair that `decode` gives. -/
theorem Step.ldrb_high (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.loadStoreImm .ldrb rt rn index))
    (h : Step m (.retired next)) : (next.core.readX .w64 rt).extractLsb' 8 56 = 0#56 :=
  Silmaril.Proofs.Machine.AArch64.Rel.step_ldrb_high fetched decoded h

/-- A step at a load into register 31 with an unsigned offset, away from
`lastInstrAddress` and with the stack pointer aligned if it is the base, ends in
`dataFault` if the byte cannot be read (`ExecRel.ldrb_zr_fault`). The outcome is a variable
here: the rules allow no other. -/
theorem Step.ldrb_zr_fault (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.loadStoreImm .ldrb 31#5 rn (.unsignedOffset imm12)))
    (notLast : m.core.pc ≠ lastInstrAddress)
    (spAligned : rn = 31#5 → m.core.sp.toNat % 16 = 0)
    (failed : loadByte m.memory (m.core.readXSP .w64 rn + BitVec.ofNat 64 imm12.toNat) = none)
    (h : Step m o) : o = .dataFault :=
  (Step.execRel_of_fetch_decode fetched decoded notLast
    (fun checks => spAligned (by simpa [Instr.checksSPAlignment] using checks)) h).ldrb_zr_fault
    failed

/-- A step that executes ADD (immediate) with register 31 as the destination writes the
stack pointer and changes no X register (`ExecRel.addImm_sp_dest`). There is no premise
about the stack pointer: the instruction is not guarded, and retires at every SP. -/
theorem Step.addImm_sp_dest (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.addSubImm w .add 31#5 rn imm12 shift12))
    (h : Step m (.retired next)) :
    next.core.regs = m.core.regs ∧ (∀ r, next.core.readX .w64 r = m.core.readX .w64 r) ∧
      next.core.sp = (Spec.addWithCarry (m.core.readXSP w rn)
        (Spec.addSubImmValue w imm12 shift12) false).1.setWidth 64 :=
  (Step.execRel_of_retired fetched decoded h).addImm_sp_dest

/-- A step that executes a 32-bit LDR leaves bits 63:32 of the target register zero, in
every form and with every pair of registers (`ExecRel.ldr_w32_high`). There is no
hypothesis about the registers: the one case in which the conclusion fails, writeback with
`rt = rn ≠ 31`, is not given by `decode` (`decode_loadStoreImm_wellFormed`). So this
statement uses a fact about the decoder as well as the rules. -/
theorem Step.ldr_w32_high (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.loadStoreImm (.ldr .w32) rt rn index))
    (h : Step m (.retired next)) : (next.core.readX .w64 rt).extractLsb' 32 32 = 0#32 :=
  Silmaril.Proofs.Machine.AArch64.Rel.step_ldr_w32_high fetched decoded h

/-- A step at an LDR into register 31 with an unsigned offset, away from
`lastInstrAddress` and with the stack pointer aligned if it is the base, ends in
`dataFault` if the bytes cannot be read (`ExecRel.ldr_zr_fault`). The outcome is a variable
here: the rules allow no other. -/
theorem Step.ldr_zr_fault (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.loadStoreImm (.ldr w) 31#5 rn (.unsignedOffset imm12)))
    (notLast : m.core.pc ≠ lastInstrAddress)
    (spAligned : rn = 31#5 → m.core.sp.toNat % 16 = 0)
    (failed : load m.memory
      (m.core.readXSP .w64 rn + BitVec.ofNat 64 (w.bits / 8 * imm12.toNat)) (w.bits / 8) = none)
    (h : Step m o) : o = .dataFault :=
  (Step.execRel_of_fetch_decode fetched decoded notLast
    (fun checks => spAligned (by simpa [Instr.checksSPAlignment] using checks)) h).ldr_zr_fault
    failed

/-- A step at a load or a store whose access fails, away from `lastInstrAddress` and with
the stack pointer aligned if it is the base, ends in `dataFault`
(`ExecRel.eq_dataFault_of_accessFails`). The outcome is a variable here: the rules allow
no other, so such a step does not retire. -/
theorem Step.eq_dataFault_of_accessFails {op : LoadStoreOp}
    (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.loadStoreImm op rt rn index))
    (notLast : m.core.pc ≠ lastInstrAddress)
    (spAligned : rn = 31#5 → m.core.sp.toNat % 16 = 0)
    (failed : op.AccessFails m rt rn index) (h : Step m o) : o = .dataFault :=
  (Step.execRel_of_fetch_decode fetched decoded notLast
    (fun checks => spAligned (by simpa [Instr.checksSPAlignment] using checks))
    h).eq_dataFault_of_accessFails failed

/-- A step that retires at an instruction other than STR leaves the memory as it was
(`ExecRel.memory_unchanged`). -/
theorem Step.memory_unchanged (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some instr)
    (notStr : ∀ w rt rn index, instr ≠ .loadStoreImm (.str w) rt rn index)
    (h : Step m (.retired next)) : next.memory = m.memory :=
  (Step.execRel_of_retired fetched decoded h).memory_unchanged notStr

/-- The memory after a step that executes a STR is the one that `store` gives at the
address of the form (`ExecRel.str_memory`). -/
theorem Step.str_memory (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.loadStoreImm (.str w) rt rn index))
    (h : Step m (.retired next)) :
    store m.memory
      (Spec.accessAddress m rn (w.bits / 8) index) (w.bits / 8)
      (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) = some next.memory :=
  (Step.execRel_of_retired fetched decoded h).str_memory

/-! ### Three statements for the runner -/

/-- If `MState.step` retires after fetching a 32-bit ADD, ADDS, SUB or SUBS (shifted
register), bits 63:32 of the destination register are zero. This is `Step.addSub_w32_high`
carried over to the runner by `Step.iff_step`; the other facts carry over the same way. -/
theorem MState.step_addSub_w32_high (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.addSubShifted .w32 op setFlags rd rn rm shift amount))
    (h : m.step = .retired next) : (next.core.readX .w64 rd).extractLsb' 32 32 = 0#32 :=
  Step.addSub_w32_high fetched decoded (Step.iff_step.mpr h)

/-- `MState.step` gives `dataFault` exactly when: a word is fetched at the PC; it decodes
to an LDRB, LDR or STR; the PC is not `lastInstrAddress`; the stack pointer is a multiple
of 16 if it is the base (`rn = 31`); and the access at the address of the form fails
(`LoadStoreOp.AccessFails`). That address is the base for post-index and the base plus the
offset otherwise, with the offset as a number (`Spec.accessAddress`). A load fails when a
byte lies in no region, in a region without read permission, or has no stored value; a
store fails when a byte lies in no region or in a region without write permission; either
fails when the bytes would pass `2^64`.

This is `Step.dataFault_inv` and the rules `executes` and `…Fault`, carried over to the
runner by `Step.iff_step`. For a concrete state every condition on the right is a fact
about the memory or a decidable fact, so the right-hand side is the way to show that a
step faults. -/
theorem MState.step_eq_dataFault_iff {m : MState} :
    m.step = .dataFault ↔
      ∃ word op rt rn index, fetch m.memory m.core.pc = some word ∧
        decode word = some (.loadStoreImm op rt rn index) ∧ m.core.pc ≠ lastInstrAddress ∧
        (rn = 31#5 → m.core.sp.toNat % 16 = 0) ∧ op.AccessFails m rt rn index :=
  Silmaril.Proofs.Machine.AArch64.Rel.step_eq_dataFault_iff

/-- `MState.step` gives `trapped imm` exactly when: a word is fetched at the PC; it decodes
to `BRK #imm`; and the PC is not `lastInstrAddress`. So a BRK at `lastInstrAddress` gives
`unsupported`, a BRK word at a misaligned PC gives `fetchFault`, and no other instruction
traps. Which word decodes to `BRK #imm` is `decode_eq_brk_iff` of
`Silmaril.Machine.AArch64.Decode.Thms`: the one with `imm` in its bits 20:5.

This is `Step.trapped_inv` and the rules `executes` and `brk`, carried over to the runner
by `Step.iff_step`. -/
theorem MState.step_eq_trapped_iff {m : MState} {imm : BitVec 16} :
    m.step = .trapped imm ↔
      ∃ word, fetch m.memory m.core.pc = some word ∧ decode word = some (.brk imm) ∧
        m.core.pc ≠ lastInstrAddress :=
  Silmaril.Proofs.Machine.AArch64.Rel.step_eq_trapped_iff

end Corollaries

end Silmaril.Machine.AArch64
