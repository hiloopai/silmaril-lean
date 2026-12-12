module

public import Silmaril.Machine.AArch64.Step.Defs

/-!
# AArch64 step: proofs

The proof for `Silmaril.Machine.AArch64.Step.Thms` that is longer than a few lines:
`step_eq_fetchFault_iff`, which says that a step gives `fetchFault` exactly when the fetch
fails, and the fact it uses, `exec_ne_fetchFault`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Step

open Silmaril.Machine.AArch64

/-- Executing an instruction never gives `fetchFault`: that outcome is for the fetch. Every
instruction but LDRB, LDR, STR and BRK ends in `retired`; BRK ends in `trapped`; LDRB, LDR
and STR end in `retired` or `dataFault`, by cases on the instruction and on its load or
store. -/
theorem exec_ne_fetchFault (instr : Instr) (m : MState) : instr.exec m ≠ .fetchFault := by
  cases instr <;> simp only [Instr.exec, ne_eq, reduceCtorEq, not_false_eq_true]
  repeat' split
  all_goals simp

/-- A step gives `fetchFault` exactly when the fetch fails. After a successful fetch the
outcome is `unsupported` (in three ways: the word does not decode, the PC is
`lastInstrAddress`, or a load or a store uses a misaligned stack pointer as its base) or
that of `Instr.exec`, and none of these is `fetchFault`. -/
theorem step_eq_fetchFault_iff {m : MState} :
    m.step = .fetchFault ↔ fetch m.memory m.core.pc = none := by
  unfold MState.step
  split
  · rename_i failed
    simp [failed]
  · rename_i word fetched
    simp only [fetched, reduceCtorEq, iff_false]
    split
    · simp
    · split
      · simp
      · split
        · simp
        · exact exec_ne_fetchFault _ _

end Silmaril.Proofs.Machine.AArch64.Step
