module

public import Silmaril.SSA.Refinement.RunUniformity.Budget.Defs
import Silmaril.Proofs.SSA.Refinement.RunUniformity.Budget

/-!
# Finite delay bounds for infinitely marked runs

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Sys.MarkBudget

variable {Z : Type*}

variable {U : Sys Z} {s : Z}

/-- One marked run supplies bounds on the successive finite gaps. -/
theorem bounded_of_inf (h : U.Inf s) : Bounded U s :=
  Proofs.bounded_of_inf h

variable {init : Z}
    (reps : ∀ x, U.Reach init x → FiniteReps U (U.tr x) ∧ FiniteReps U (U.move x true))

include reps in
/-- In a system locally finite up to simulation, tests of every finite
length with common delay bounds give one linked marked run. -/
theorem inf_iff_bounded : U.Inf init ↔ Bounded U init :=
  Proofs.inf_iff_bounded reps

end SSA.Sys.MarkBudget
