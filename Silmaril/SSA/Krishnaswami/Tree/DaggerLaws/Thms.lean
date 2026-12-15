module

public import Silmaril.SSA.Krishnaswami.Tree.Dagger.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Tree.DaggerLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/DaggerLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of iteration on trees (lab-assertions-theory.md 2.4)

`Tree.dagger c` is the iteration of the ω-continuous monad of trees at the one-point context.
So it has the laws of `Dom/ContMonad`: naturality (`dagger_bind`) and the codiagonal law
(`dagger_codiag`).  With `dagger_fix` these are what fix-β, fix-nat and fix-diag need.
-/

@[expose] public section

universe u

namespace SSA

open OmegaCompletePartialOrder Dom

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y Z : Type u}

/-- `c†` is the iteration of the monad of trees, at the context with one point. -/
theorem dagger_eq_iter (c : X → Tree R (Y ⊕ X)) (x : X) :
    dagger c x = (contMonad R).iter (Δ := PUnit) (fun p => c p.2) (PUnit.unit, x) :=
  proof_dagger_eq_iter c x

/-- Naturality: `c† ; h = (c ; [h ; inl, inr])†`. -/
theorem dagger_bind (c : X → Tree R (Y ⊕ X)) (h : Y → Tree R Z) (x : X) :
    bind (dagger c x) h =
      dagger (fun x => bind (c x)
        (Sum.elim (fun y => bind (h y) fun z => ret (Sum.inl z)) fun x' => ret (Sum.inr x'))) x :=
  proof_dagger_bind c h x

/-- The codiagonal law: `(c†)† = (c ; [id, inr])†`. -/
theorem dagger_codiag (c : X → Tree R ((Y ⊕ X) ⊕ X)) (x : X) :
    dagger (dagger c) x =
      dagger (fun x => bind (c x) (Sum.elim ret fun x' => ret (Sum.inr x'))) x :=
  proof_dagger_codiag c x

end Tree

end SSA
