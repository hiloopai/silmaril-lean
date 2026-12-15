module

public import Silmaril.SSA.Krishnaswami.Tree.Dagger.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/DaggerLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open OmegaCompletePartialOrder Dom

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y Z : Type u}

theorem proof_dagger_eq_iter (c : X → Tree R (Y ⊕ X)) (x : X) :
    dagger c x = (contMonad R).iter (Δ := PUnit) (fun p => c p.2) (PUnit.unit, x) := by
  have h := lfp_fusion (F := (contMonad R).iterF (Δ := PUnit) (fun p => c p.2)) (G := dagF c)
    (u := fun (φ : PUnit.{u + 1} × X → Tree R Y) (x : X) => φ (PUnit.unit, x))
    ((contMonad R).iterF_cont _) (dagF_cont c)
    (ωScottContinuous.of_apply₂ fun x => ωScottContinuous.apply (PUnit.unit, x)) rfl
    fun _ => rfl
  exact (congrFun h x).symm

theorem proof_dagger_bind (c : X → Tree R (Y ⊕ X)) (h : Y → Tree R Z) (x : X) :
    bind (dagger c x) h =
      dagger (fun x => bind (c x)
        (Sum.elim (fun y => bind (h y) fun z => ret (Sum.inl z)) fun x' => ret (Sum.inr x'))) x := by
  have key := congrFun ((contMonad R).iter_bind (Δ := PUnit) (fun p => c p.2) (fun p => h p.2))
    (PUnit.unit, x)
  rw [proof_dagger_eq_iter, proof_dagger_eq_iter]
  refine key.trans ?_
  congr 1

theorem proof_dagger_codiag (c : X → Tree R ((Y ⊕ X) ⊕ X)) (x : X) :
    dagger (dagger c) x =
      dagger (fun x => bind (c x) (Sum.elim ret fun x' => ret (Sum.inr x'))) x := by
  have key := congrFun ((contMonad R).iter_codiag (Δ := PUnit) (fun p => c p.2)) (PUnit.unit, x)
  rw [proof_dagger_eq_iter, proof_dagger_eq_iter]
  have e1 : (fun p : PUnit.{u + 1} × X => dagger c p.2) =
      (contMonad R).iter (Δ := PUnit) (fun p => c p.2) := by
    funext p
    exact proof_dagger_eq_iter c p.2
  rw [e1]
  refine key.trans ?_
  congr 1
  funext p
  show bind (c p.2) _ = bind (c p.2) _
  congr 1
  funext z
  rcases z with (y | x') | x' <;> rfl

end Tree

end SSA
