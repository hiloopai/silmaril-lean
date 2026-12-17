module

public import Silmaril.SSA.Refinement.RunUniformity.Counter.Defs
public import Silmaril.SSA.Refinement.RunUniformity.Budget.Thms
import Silmaril.Proofs.SSA.Refinement.RunUniformity.Counter

/-!
# Unbounded delay without unbounded branching

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Sys.MarkBudget

/-- The counter has finite branching even before quotienting. -/
theorem counter_reps (s : ℕ ⊕ ℕ) :
    FiniteReps counter (counter.tr s) ∧ FiniteReps counter (counter.move s true) :=
  Proofs.counter_reps s

/-- The order of the budget and prefix quantifiers matters even
when the only choice is between taking a step and taking a mark. -/
theorem counter_separates :
    Many counter (.inl 0) ∧ ¬ Bounded counter (.inl 0) ∧ ¬ counter.Inf (.inl 0) ∧ Stall counter (.inl 0) :=
  Proofs.counter_separates

end SSA.Sys.MarkBudget
