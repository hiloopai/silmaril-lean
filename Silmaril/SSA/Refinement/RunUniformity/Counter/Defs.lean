module

public import Silmaril.SSA.Refinement.RunUniformity.Budget.Defs

/-!
# Unbounded delay without unbounded branching

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Sys.MarkBudget

/-- A scheduling example outside the heap model. Internal steps on
the left earn credit. The first mark switches sides, committing to
the remaining credit. Each kind of transition is deterministic. -/
def counter : Sys (ℕ ⊕ ℕ) where
  step s t := match s with
    | .inl n => t = .inl (n + 1)
    | .inr _ => False
  move s b t := b = true ∧ match s with
    | .inl n => t = .inr n
    | .inr 0 => False
    | .inr (n + 1) => t = .inr n
  bot _ := False

end SSA.Sys.MarkBudget
