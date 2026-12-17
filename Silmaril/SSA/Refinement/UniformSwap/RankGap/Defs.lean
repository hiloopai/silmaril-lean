module

public import Silmaril.SSA.Refinement.UniformSwap.Rank.Thms

/-!
# A separation above all finite mark counts

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Sys.MarkRank

variable {Z Z' : Type u}

/-- Both starts admit every finite mark count but neither has an
infinite marked run. A well-founded test still separates them. -/
structure Gap (U : Sys Z) (s : Z) (V : Sys Z') (t : Z') : Prop where
  sourceFinite : ∀ n, Pass U (count n) s
  targetFinite : ∀ n, Pass V (count n) t
  sourceNo : ¬ U.Inf s
  targetNo : ¬ V.Inf t
  test : ∃ k : Test.{u}, Pass U k s ∧ ¬ Pass V k t

end SSA.Sys.MarkRank
