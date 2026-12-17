module

public import Silmaril.SSA.CASViewRefinement.Examples.Defs
import Silmaril.Proofs.SSA.CASViewRefinement.Gap

/-! Scheduled CAS tests for Neel Krishnaswami's physical RA model. -/

public section
namespace SSA.CASViewRefinement.Examples

open Nom RAV
variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {m : Mem A}

/-- Krishnaswami's two-message example gives strict inclusion on the physical
scheduler. The prefix returns through the new reply, while the direct test
can also return the old one. -/
theorem strict (e : m.val l = some ⟨CASDiscard.history l (.num 0) (.num 1)⟩) :
    let V := RA.View.pt l 1
    let c := start (discard l (.num 0) (.num 0) (test l)) V
    let d := start (test l) V
    Refines c m d m ∧ RPoolExitsV (Atomic.mach A) c m ∅ (.inl (.num 1)) (RA.View.pt l 2) m ∧
      ¬ Pool.OutLe (observed d m) (observed c m) :=
  Proofs.strict e

/-- A gapped input refutes erased inclusion even though the last value differs
from the expected one. Both pools are safe. A successful same-value write
enables an extra mismatch reply in the continuation. -/
theorem gap_separates :
    let r := discard 1 (.num 5) (.num 5) (test (0 : ℕ))
    ∃ V m W n h, m.val 0 = some ⟨h⟩ ∧ ¬ h.Chain ∧ h.lastVal ≠ .num 0 ∧
      CASOutcomes.Step 0 (.num 0) (.num 0) V m (.inr .unit) W n ∧
      RPoolExitsV (Atomic.mach ℕ) (start r W) n ∅ (.inl (.num 0)) W n ∧
      let c := start (discard 0 (.num 0) (.num 0) r) V
      let d := start r V
      ¬ RPoolFaults (Atomic.mach ℕ) c m ∧ ¬ RPoolFaults (Atomic.mach ℕ) d m ∧
      RPoolExitsV (Atomic.mach ℕ) c m ∅ (.inl (.num 0)) W n ∧
      (¬ ∃ B Z p, RPoolExitsV (Atomic.mach ℕ) d m B (.inl (.num 0)) Z p) ∧
      ¬ Pool.OutLe (observed c m) (observed d m) :=
  Proofs.gap_separates

end SSA.CASViewRefinement.Examples
