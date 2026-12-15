module

public import Silmaril.SSA.Krishnaswami.Model.RelMonad.Part2.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.RelMonad.Part3

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RelMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

/-- The bijection `relEquiv` commutes with iteration: reachability for the loop body `ĝ` is a
run of `g`. -/
theorem relEquiv_iter {Δ A B : Type u} (g : Δ × A → Set (B ⊕ A)) :
    relEquiv.fwd (rel.iter g) = (powerset.{u}).toIndexedElgotFreyd.iter (relEquiv.fwd g) :=
  proof_relEquiv_iter g

/-- The iteration of `TypeModel.rel` is the iteration of the powerset monad's indexed Elgot Freyd
category, transported along `relEquiv`. -/
theorem rel_iter_eq {Δ A B : Type u} (g : Δ × A → Set (B ⊕ A)) :
    rel.iter g = (IterOn.ofEquiv (powerset.{u}).toIndexedElgotFreyd relEquiv).iter g := by
  change _ = relEquiv.inv ((powerset.{u}).toIndexedElgotFreyd.iter (relEquiv.fwd g))
  rw [← relEquiv_iter]
  exact (relEquiv.inv_fwd _).symm

end TypeModel

end SSA
