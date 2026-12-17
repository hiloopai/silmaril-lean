module

public import Silmaril.SSA.Refinement.UniformSwap.Rank.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolWeak.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankTests

/-!
# Testing infinitely many marks without finite branching

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Sys.MarkRank

variable {Z Z' : Type u}

variable {U : Sys Z} {V : Sys Z'} {s t : Z}

/-- Prepend any finite path to a successful demand. -/
theorem pass_of_reach (k : Test.{u}) (r : U.Reach s t) (h : Pass U k t) : Pass U k s :=
  Proofs.pre k r h

/-- The index families can be as large as the state space. No bounds
on quiet steps or branching are needed. -/
theorem inf_iff : U.Inf s ↔ ∀ k : Test.{u}, Pass U k s :=
  Proofs.inf_iff

/-- A simulation of marked moves and steps preserves every test. -/
theorem below_of_sim {R : Z → Z' → Prop} (h : U.Sim V R) {x y} (hr : R x y) : Below U x V y :=
  Proofs.of_sim h hr

/-- Weak simulation also allows internal stuttering. -/
theorem below_of_wsim {R : Z → Z' → Prop} {μ : Z → Nat} (h : U.WSim V R μ)
    {x y} (hr : R x y) : Below U x V y :=
  Proofs.of_wsim h hr

end SSA.Sys.MarkRank
