module

public import Silmaril.SSA.PoolTraces.Uniformity.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Safety.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms

/-!
# The counterexample with Neel Krishnaswami's revised safety rules

All the formulas of this machine are precise. The existing safety
comparison therefore transports every postcondition, and the two
orders use exactly the same observations.
-/

public section

namespace SSA.Pool.PoolTraces.Uniformity

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {X : Type} [Nominal ℤ X] {c d : Code X} {D : Finset ℤ} {p : Share}

/-- This includes both loop invariants and any exit postcondition. -/
theorem safety_iff {Q Sp} :
    machine.SafeDRev sem Q Sp D c p ↔ machine.SafeD sem Q Sp D c p :=
  Machine.SafeDRev.iff_pinned precise

theorem le_iff : Pool.LeRev machine sem D c d p ↔ Pool.Le machine sem D c d p :=
  ⟨fun h => ⟨safety_iff.1 h.safe, safety_iff.1 h.safe', h.shows⟩,
    fun h => ⟨safety_iff.2 h.safe, safety_iff.2 h.safe', h.shows⟩⟩

theorem squareRev {x : ℕ × ℤ} (h0 : 0 ∈ D) (hx : Supports (↑D : Set ℤ) (Tree.ret x : Code _))
    (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    Pool.EquivRev machine sem D (projected x) (ranked (forgetKey x)) p :=
  let h := square h0 hx hm
  ⟨le_iff.2 h.1, le_iff.2 h.2⟩

theorem notLeRev :
    ¬ Pool.LeRev machine sem {0} (Tree.dagger linked (0, 0)) (Tree.dagger ranked (forgetKey (0, 0))) emp :=
  fun h => notLe (le_iff.1 h)

end SSA.Pool.PoolTraces.Uniformity
