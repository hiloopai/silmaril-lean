module

public import Silmaril.SSA.Refinement.UniformSwap.RankGap.Defs
public import Silmaril.SSA.Refinement.RunUniformity.Budget.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankGap

/-!
# The only possible separation after mark transfer

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Sys.MarkRank

variable {Z Z' : Type u}

variable {U : Sys Z} {V : Sys Z'} {s : Z} {t : Z'}

/-- Finite chains coincide with the ordinary, unbudgeted counts. -/
theorem count_iff (n : ℕ) : Pass U (count n) s ↔ MarkBudget.Can U n s :=
  Proofs.count_iff n

/-- If the first state has bounded mark capacity, a chain suffices. -/
theorem bounded_below (n : ℕ) (no : ¬ Pass U (count (n + 1)) s)
    (yes : Pass V (count n) t) : Below U s V t :=
  Proofs.bounded_below n no yes

/-- After finite and infinite mark transfer, the only possible
difference is between two well-founded, unbounded mark trees. -/
theorem not_below_iff (finite : ∀ n, Pass U (count n) s → Pass V (count n) t)
    (infinite : U.Inf s → V.Inf t) : ¬ Below U s V t ↔ Gap U s V t :=
  Proofs.not_below_iff finite infinite

end SSA.Sys.MarkRank
