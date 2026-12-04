module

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
  `ExecRel.subs_inv`, `ExecRel.csel_inv`, `ExecRel.csinv_inv`: each kind of instruction
  read backwards. If the rules allow an outcome, it is the outcome of the rule for that
  instruction; for a select, of one of its two rules, with that rule's premise. They are
  proved from the rules alone, by cases, without the runner.

**A whole step.**

* `Step.step_eq`: an outcome the rules allow is the outcome of `MState.step`.
* `Step.of_step`: the outcome of `MState.step` is allowed by the rules.
* `Step.iff_step`: the two together. `Step m o` holds exactly when `m.step = o`.
* `Step.unique`: the rules allow at most one outcome for a step in a state.
* `Step.eq_fetchFault_of_fetch_none`, `Step.eq_unsupported_of_decode_none`,
  `Step.eq_unsupported_of_last_address`, `Step.execRel_of_fetch_decode`: the four rules
  read backwards. Under the premises of a rule, the rules allow only what that rule gives.
* `Step.retired_inv`, `Step.execRel_of_retired`: a step that retires fetched a word,
  decoded it, was not at `lastInstrAddress`, and executed the instruction by a rule of
  `ExecRel`.

  These six are proved from the rules alone, by cases, without the runner.

**What the rules give.** Five facts about registers, each for `ExecRel` and for `Step`.
These ten are proved from the rules, by cases, without the runner. The eleventh statement,
`MState.step_addSub_w32_high`, is about the runner and goes through `Step.iff_step`.

* `ExecRel.addSub_w32_high`, `ExecRel.condSelect_w32_high`, `Step.addSub_w32_high`,
  `Step.condSelect_w32_high`: after a 32-bit ADD, ADDS, SUB, SUBS, CSEL or CSINV, bits
  63:32 of the destination register are zero.
* `ExecRel.addSub_zr_dest`, `ExecRel.condSelect_zr_dest`, `Step.addSub_zr_dest`,
  `Step.condSelect_zr_dest`: with register 31 as the destination, the registers, the stack
  pointer and the memory stay as they were. CMP is the case SUBS.
* `ExecRel.csinv_zr_else`, `Step.csinv_zr_else`: CSINV with the zero register as the second
  operand and a condition that does not hold writes all ones.
* `MState.step_addSub_w32_high`: the first fact for the runner. It shows how
  `Step.iff_step` carries a statement about the rules over to `MState.step`.

**The flags as whole numbers.** The rules state the flags with `Spec.addWithCarry`, Arm's
`AddWithCarry` over `Nat` and `Int`, and the conditions with `Spec.condHolds`, the table of
condition codes (`Silmaril.Machine.AArch64.Flags.Defs`). So a statement about `ExecRel` or
`Step` already is a statement in terms of these two; nothing more is proved here for that.

## What agreement shows

The rules use `Spec.addWithCarry` and `Spec.condHolds`; the runner uses `addWithCarry` and
`condHolds`. The proof adds no new arithmetic evidence beyond `addWithCarry_eq_spec_of_pos`
and `condHolds_eq_spec` of `Silmaril.Machine.AArch64.Flags.Thms`. It shows that the rules
and the runner put the pieces together in the same way: which registers are read, whether
the second operand is inverted, what the carry-in is, whether the flags are written, which
branch a select takes, and what the PC becomes. For a whole step, `Step.iff_step` shows in
addition that the rules and the runner end a step in the same way: `fetchFault` when no
word is fetched, `unsupported` when the word is not decoded or the PC is
`lastInstrAddress`, and otherwise the outcome of the decoded instruction.

## What agreement does not show

* **The decoder.** Both sides of `ExecRel.iff_exec` take a decoded `Instr`. Both sides of
  `Step.iff_step` call the same `decode`. Whether a word decodes to the right `Instr` is
  no part of either.
* **Anything about hardware.** Both sides are written by hand from the Arm text.
* **The shared pieces.** `State.readX`, `State.writeX`, `State.setPC`, `State.setNZCV` and
  `shiftReg` have no second version. The rules and the runner use the same five functions,
  so a mistake in one of them would be in both. For `Step.iff_step` the same holds for
  `fetch`, `decode` and `lastInstrAddress`: the rules of `Step` and `MState.step` use the
  same three, so the theorem does not check them. That covers the alignment test, the
  permission test and the byte order of a fetch, and the choice of `lastInstrAddress`.
* **A mistake made the same way twice.** The rules and the runner were written from the
  same Arm lines and have the same shape, so the proof is a rewrite. A reading mistake
  that is in both would pass (module documentation of `…Rel.Defs`).
* **A whole step, for the `ExecRel` statements.** They are about `Instr.exec`, at every PC.
  Fetch, decode and the guard at `lastInstrAddress` are no part of them. Those are in the
  rules of `Step` and in the statements about `Step`.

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

variable {m : MState} {o : Outcome} {w : Width} {rd rn rm : Reg} {shift : ShiftType}
  {amount : BitVec 6} {cond : BitVec 4}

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
step in the state `m` exactly when `MState.step` gives `o`. Both sides use the same
`fetch`, `decode` and `lastInstrAddress`, so this does not check those three, and it says
nothing about hardware (module documentation). -/
theorem Step.iff_step {m : MState} {o : Outcome} : Step m o ↔ m.step = o :=
  ⟨Step.step_eq, fun h => h ▸ Step.of_step m⟩

/-- The rules allow at most one outcome for a step in a state. Two rules can apply to the
same state, `decodeRejects` and `lastAddress`; they then give the same outcome. The proof
goes through the runner (`Step.step_eq`), as that of `ExecRel.unique` does. -/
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

/-- If the fetched word decodes to `instr` and the PC is not `lastInstrAddress`, every
outcome the rules allow for the step is an outcome that `ExecRel` allows for `instr`. -/
theorem Step.execRel_of_fetch_decode (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some instr) (notLast : m.core.pc ≠ lastInstrAddress)
    (h : Step m o) : ExecRel instr m o :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_of_fetch_decode fetched decoded notLast h

/-- A step that retires was made by the rule `executes`: a word was fetched, it decoded to
an instruction, the PC was not `lastInstrAddress`, and `ExecRel` allows the outcome for
that instruction. The other three rules end in `fetchFault` or `unsupported`. -/
theorem Step.retired_inv (h : Step m (.retired next)) :
    ∃ word instr, fetch m.memory m.core.pc = some word ∧ decode word = some instr ∧
      m.core.pc ≠ lastInstrAddress ∧ ExecRel instr m (.retired next) := by
  cases h with
  | executes fetched decoded notLast rule => exact ⟨_, _, fetched, decoded, notLast, rule⟩

/-- If a step retires and the fetched word decodes to `instr`, then `ExecRel` allows the
outcome for `instr`. There is no premise about `lastInstrAddress`: a step that retires is
not at that address. -/
theorem Step.execRel_of_retired (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some instr) (h : Step m (.retired next)) :
    ExecRel instr m (.retired next) :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_of_step_retired fetched decoded h

end StepInversion

/-! ## What the rules give

Facts about the registers after an instruction, first for one decoded instruction and then
for a whole step. Those about `ExecRel` and `Step` are proved from the rules, by cases; the
runner is not used. The last statement of the section, `MState.step_addSub_w32_high`, is
about the runner.

They come from Arm's register accessor `X{}`, `shared_pseudocode.xml:20846-20868`. Its
setter writes `_R[[n]] = ZeroExtend{64}(value);`, and only `if n != 31`; its getter has
`return Zeros{rw};` for register 31. -/

section Corollaries

variable {m next : MState} {word : BitVec 32} {w : Width} {op : AddSubOp} {sel : CondSelOp}
  {setFlags : Bool} {rd rn rm : Reg} {shift : ShiftType} {amount : BitVec 6} {cond : BitVec 4}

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

/-! ### One of them for the runner -/

/-- If `MState.step` retires after fetching a 32-bit ADD, ADDS, SUB or SUBS (shifted
register), bits 63:32 of the destination register are zero. This is `Step.addSub_w32_high`
carried over to the runner by `Step.iff_step`; the other facts carry over the same way. -/
theorem MState.step_addSub_w32_high (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some (.addSubShifted .w32 op setFlags rd rn rm shift amount))
    (h : m.step = .retired next) : (next.core.readX .w64 rd).extractLsb' 32 32 = 0#32 :=
  Step.addSub_w32_high fetched decoded (Step.iff_step.mpr h)

end Corollaries

end Silmaril.Machine.AArch64
