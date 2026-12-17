module

public import Silmaril.SSA.Refinement.RunUniformity.Budget.Defs

/-!
# Minimum waiting times for finite demands

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Sys.MarkBudget

variable {Z : Type*}

/-- Exactly `k` internal steps, one observer move of either kind,
then a finite run with at least `n` further marks. -/
inductive Delay (U : Sys Z) (n : ℕ) : ℕ → Z → Prop
  | now {s t b} : U.move s b t → Can U n t → Delay U n 0 s
  | wait {s t k} : U.step s t → Delay U n k t → Delay U n (k + 1) s

/-- One reachable path of internal steps. Each prefix lies on
shortest paths to the next move for arbitrarily large remaining
demands. Any move out of this region loses unbounded demand. -/
structure Escape (U : Sys Z) (s : Z) (path : ℕ → Z) : Prop where
  reach : U.Reach s (path 0)
  step : ∀ i, U.step (path i) (path (i + 1))
  optimal : ∀ i m, ∃ n ≥ m, ∃ k, Delay U n k (path i) ∧
    ∀ j, Delay U n j (path 0) → i + k ≤ j
  loss : ∀ v b w, U.SReach (path 0) v → U.move v b w → ¬ Many U w

end SSA.Sys.MarkBudget
