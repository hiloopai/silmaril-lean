module

public import Silmaril.SSA.Refinement.UniformSwap.RankOrdinal.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankOrdinal

/-!
# The ordinal obstruction above all finite tests

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Sys.MarkRank

variable {Z Z' : Type u}
variable {U : Sys Z} {V : Sys Z'} {s : Z} {t : Z'}

/-- Only unmarked progress may continue indefinitely. -/
theorem acc_iff : Acc (Next U) s ↔ ¬ U.Inf s :=
  Proofs.acc_iff

/-- In the absence of infinitely many marks, tests measure the
mark-to-mark ordinal rank exactly. -/
theorem pass_iff_height (a : Acc (Next U) s) (k : Test.{u}) : Pass U k s ↔ height k ≤ a.rank :=
  Proofs.pass_iff_height a k

/-- Some test reaches the rank itself, including at a limit ordinal. -/
theorem exists_height (a : Acc (Next U) s) : ∃ k : Test.{u}, height k = a.rank :=
  Proofs.exists_height a

/-- Comparison of all tests reduces to a single ordinal inequality. -/
theorem below_iff_rank (a : Acc (Next U) s) (b : Acc (Next V) t) : Below U s V t ↔ a.rank ≤ b.rank :=
  Proofs.below_iff_rank a b

/-- Finite chain heights are natural numbers. -/
theorem height_count (n : ℕ) : height (count.{u} n) = n :=
  Proofs.height_count n

/-- A one-round gap requires a strict rank decrease above all
finite mark counts. The converse holds for the gap, which alone
does not imply failure of a feedback equation. -/
theorem gap_iff_rank : Gap U s V t ↔
    ∃ (a : Acc (Next U) s) (b : Acc (Next V) t), Ordinal.omega0 ≤ b.rank ∧ b.rank < a.rank :=
  Proofs.gap_iff_rank

end SSA.Sys.MarkRank
