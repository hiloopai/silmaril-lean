module

public import Silmaril.SSA.CASViewRefinement.Examples.Defs
import Silmaril.Proofs.SSA.CASViewRefinement.Examples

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

end SSA.CASViewRefinement.Examples
