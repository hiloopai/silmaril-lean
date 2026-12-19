module

public import Silmaril.Machine.AArch64.Step.Defs

/-!
# AArch64 step: proofs about steps that retire

The proof of `step_eq_retired_iff` for `Silmaril.Machine.AArch64.Step.Thms`: a step
retires exactly when a word is fetched and decoded, the PC is not `lastInstrAddress`, the
stack pointer is aligned if the instruction is a load or a store that uses it as its base,
and executing the instruction retires.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Step

open Silmaril.Machine.AArch64

/-- A step retires with `next` exactly when it fetches a word, decodes it to an
instruction, is not at `lastInstrAddress`, has SP bits `[3:0]` equal to `0000` if the
instruction calls `CheckSPAlignment()`, and `Instr.exec` of that instruction retires with
`next`. -/
theorem step_eq_retired_iff {m next : MState} :
    m.step = .retired next ↔
      ∃ word instr, fetch m.memory m.core.pc = some word ∧ decode word = some instr ∧
        m.core.pc ≠ lastInstrAddress ∧
        (instr.checksSPAlignment = true → m.core.sp.extractLsb' 0 4 = 0b0000#4) ∧
        instr.exec m = .retired next := by
  unfold MState.step
  split
  · simp_all
  · split
    · simp_all
    · split
      · simp_all
      · split <;> simp_all

end Silmaril.Proofs.Machine.AArch64.Step
