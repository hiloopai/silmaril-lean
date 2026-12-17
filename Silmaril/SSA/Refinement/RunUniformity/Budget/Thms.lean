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

variable {n : ℕ}

/-- Any smaller finite demand can be met. -/
theorem can_le {j} (c : Can U n s) (le : j ≤ n) : Can U j s :=
  Proofs.can_le c le

/-- Dropping uniformity in the delay bounds gives only finite feasibility. -/
theorem many_iff : Many U s ↔ ∀ n, ∃ b, Prefix U b 0 n s :=
  Proofs.many_iff

/-- If unmarked moves consume a finite word, failure of the infinite
test forces a reachable infinite chain of actual internal steps, each
still permitting arbitrarily many marks. -/
theorem stall_of_failure (h : Many U s) (no : ¬ U.Inf s)
    (rep : ∀ t, U.Reach s t → FiniteReps U (U.tr t)) (rank : Z → ℕ)
    (step : ∀ v w, U.step v w → rank w ≤ rank v)
    (quiet : ∀ v w, U.move v false w → rank w < rank v) : Stall U s :=
  Proofs.stall_of_failure h no rep rank step quiet

end SSA.Sys.MarkBudget
