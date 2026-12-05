module

public import Silmaril.Machine.AArch64.Rel.Defs
public import Silmaril.Machine.AArch64.Step.Thms

/-!
# AArch64 execute, written as rules: proofs of agreement with the runner

The two halves of `ExecRel.iff_exec` for `Silmaril.Machine.AArch64.Rel.Thms`.

* `exec_eq_of_execRel`: an outcome the rules allow is the outcome of `Instr.exec`. By cases
  on the rule. An add or subtract rule is one rewrite with the equation for `Instr.exec`
  and `addWithCarry_eq_spec_of_pos`; a select rule is `condHolds_eq_spec` and the premise
  of the rule.
* `execRel_exec`: the outcome of `Instr.exec` is allowed by a rule. By cases on the
  instruction, then on `op` and `setFlags`, or on the value of the condition.

No arithmetic is proved here. The flag formulas and the condition table are compared in
`Silmaril.Machine.AArch64.Flags.Thms`. `addWithCarry_eq_spec_of_pos` needs a width greater
than zero; both data sizes, 32 and 64 bits, are.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Rel

open Silmaril.Machine.AArch64

/-- If the rules allow the outcome `o` for `instr` in `m`, then `Instr.exec` gives `o`. -/
theorem exec_eq_of_execRel {instr : Instr} {m : MState} {o : Outcome}
    (h : ExecRel instr m o) : instr.exec m = o := by
  cases h with
  | ret => rfl
  | add m w =>
    rw [Instr.exec_add, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits)]
  | adds m w =>
    rw [Instr.exec_adds, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits)]
  | sub m w =>
    rw [Instr.exec_sub, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits)]
  | subs m w =>
    rw [Instr.exec_subs, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits)]
  | cselHolds _ _ _ _ holds => rw [Instr.exec_csel, condHolds_eq_spec, holds]; rfl
  | cselElse _ _ _ _ fails => rw [Instr.exec_csel, condHolds_eq_spec, fails]; rfl
  | csinvHolds _ _ _ _ holds => rw [Instr.exec_csinv, condHolds_eq_spec, holds]; rfl
  | csinvElse _ _ _ _ fails => rw [Instr.exec_csinv, condHolds_eq_spec, fails]; rfl

/-- The outcome of `Instr.exec` is allowed by a rule, for every instruction and state. -/
theorem execRel_exec (instr : Instr) (m : MState) : ExecRel instr m (instr.exec m) := by
  cases instr with
  | addSubShifted w op setFlags rd rn rm shift amount =>
    have pos : 0 < w.bits := by cases w <;> decide
    cases op <;> cases setFlags
    · rw [Instr.exec_add, addWithCarry_eq_spec_of_pos pos]
      exact .add m w rd rn rm shift amount
    · rw [Instr.exec_adds, addWithCarry_eq_spec_of_pos pos]
      exact .adds m w rd rn rm shift amount
    · rw [Instr.exec_sub, addWithCarry_eq_spec_of_pos pos]
      exact .sub m w rd rn rm shift amount
    · rw [Instr.exec_subs, addWithCarry_eq_spec_of_pos pos]
      exact .subs m w rd rn rm shift amount
  | condSelect w op rd rn rm cond =>
    cases h : Spec.condHolds cond m.core.nzcv <;> cases op
    · rw [Instr.exec_csel, condHolds_eq_spec, h]
      exact .cselElse w rd rn rm h
    · rw [Instr.exec_csinv, condHolds_eq_spec, h]
      exact .csinvElse w rd rn rm h
    · rw [Instr.exec_csel, condHolds_eq_spec, h]
      exact .cselHolds w rd rn rm h
    · rw [Instr.exec_csinv, condHolds_eq_spec, h]
      exact .csinvHolds w rd rn rm h
  | ret rn => exact .ret m rn

end Silmaril.Proofs.Machine.AArch64.Rel
