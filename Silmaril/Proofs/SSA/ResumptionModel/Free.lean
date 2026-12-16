module

public import Silmaril.SSA.ResumptionModel.Trees.Thms

/-! Agreement of iteration, including silent divergence, and freeness on instances. -/

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open CategoryTheory Calco2019

universe u
variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

private theorem loop_bottom (f : X → Maybe.Types.Model (Y ⊕ X)) (B : X → Prop)
    (closed : ∀ x, B x → f x = .inr .unit ∨ ∃ x', f x = .inl (.inr x') ∧ B x')
    {x : X} (hx : B x) : Elgot.iter f x = .inr .unit := by
  let g := fun x => (Maybe.Types.observe _).symm (f x)
  have hg : Elgot.iter g x = Part.none := by
    apply Part.eq_none_iff.mpr
    intro y hy
    refine Elgot.Part.iter_induction g (fun a _ => ¬ B a) ?_ ?_ hy hx
    · intro a b hab ha
      rcases closed a ha with e | ⟨a', e, _⟩
      · exact Part.notMem_none _ (show _ ∈ Part.none from by unfold g at hab; rw [e] at hab; exact hab)
      · unfold g at hab
        rw [e] at hab
        exact Sum.inl_ne_inr (Part.mem_some_iff.mp hab)
    · intro a a' b hab ih ha
      rcases closed a ha with e | ⟨a'', e, h⟩
      · exact Part.notMem_none _ (show _ ∈ Part.none from by unfold g at hab; rw [e] at hab; exact hab)
      · unfold g at hab
        rw [e] at hab
        exact ih ((Sum.inr.inj (Part.mem_some_iff.mp hab)).symm ▸ h)
  change Maybe.Types.observe _ (Elgot.iter g x) = _
  rw [hg]
  exact (Maybe.Types.observe Y).apply_symm_apply (.inr .unit)

theorem iterate_eq (f : X → SSA.Tree R (Y ⊕ X))
    (hf : (family R).ResumptionGuard (trees R) (Y := Y) (Z := X) (TypeCat.ofHom f)) (x : X) :
    (family R).iterateResumption (trees R) (TypeCat.ofHom f) hf x = SSA.Tree.dagger f x := by
  let H : X → SSA.Tree R Y := (family R).iterateResumption (trees R) (TypeCat.ofHom f) hf
  refine SSA.Tree.eq_dagger_of_fix (H := H) ?_ ?_ x
  · intro z
    have he := ConcreteCategory.congr_hom
      ((family R).iterateResumption_fixpoint (trees R) (TypeCat.ofHom f) hf).symm z
    refine he.trans ((extend_eq (Sum.elim ((trees R).unit Y) H) (f z)).trans ?_)
    rw [show (⇑((trees R).unit Y) : Y → SSA.Tree R Y) = SSA.Tree.ret from funext unit_eq]
  · intro z hz
    let D := Node R (SSA.Tree R (Y ⊕ X))
    let body : X → Maybe.Types.Model ((Y ⊕ D) ⊕ X) := fun a =>
      Maybe.Types.elgot.monad.map (Exception.rearrange typeCoproducts D) (observe (X := Y ⊕ X) (f a))
    have hb : (family R).diamond (trees R) (TypeCat.ofHom f) hf z = .inr .unit := by
      change Elgot.iter body z = _
      refine loop_bottom body (fun a => SSA.Tree.dagger f a = ⊥) ?_ hz
      intro a ha
      rw [SSA.Tree.dagger_fix] at ha
      rcases SSA.Tree.bind_eq_bot ha with e | ⟨v, e, hv⟩
      · left
        unfold body
        rw [e, observe_bot]
        rfl
      · cases v with
        | inl y => exact (SSA.Tree.bot_ne_ret y hv.symm).elim
        | inr a' =>
          refine Or.inr ⟨a', ?_, hv⟩
          unfold body
          rw [e, observe_ret]
          rfl
    apply observe_injective
    rw [observe_bot]
    refine (ConcreteCategory.congr_hom
      ((family R).iterateResumption_characterization (trees R) (TypeCat.ofHom f) hf).1 z).trans ?_
    rw [types_comp_apply, hb]
    rfl

variable (S : Maybe.TotalElgot (typeCoproducts : Coproducts (Type u)))
    (g : ∀ a : Act, S.obj.monad.obj (R a))

private def algebra : operations R ⟶ (S.obj.monad : Type u ⥤ Type u) where
  app _ := TypeCat.ofHom fun z => S.obj.monad.map (TypeCat.ofHom z.2) (g z.1)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, k⟩
    exact S.obj.monad.toFunctor.map_comp_apply (TypeCat.ofHom k) f (g a)

theorem freeInstances :
    ∃! k : free R ⟶ S, ∀ a : Act,
      k.hom.hom.app (R a) (SSA.Tree.node a SSA.Tree.ret) = g a := by
  have iff' (k : free R ⟶ S) :
      Exception.suspension Maybe.Types.elgot (operations R) (trees R) ≫
          k.hom.hom.toNatTrans = algebra S g ↔
        ∀ a : Act, k.hom.hom.app (R a) (SSA.Tree.node a SSA.Tree.ret) = g a := by
    let τ := Exception.suspension Maybe.Types.elgot (operations R) (trees R) ≫ k.hom.hom.toNatTrans
    have gen (a : Act) : τ.app (R a) ⟨a, id⟩ =
        k.hom.hom.app (R a) (SSA.Tree.node a SSA.Tree.ret) :=
      congrArg (k.hom.hom.app (R a)) (suspension_eq a id)
    constructor
    · intro e a
      rw [← gen, show τ = algebra S g from e]
      exact S.obj.monad.toFunctor.map_id_apply _ _
    · intro e
      apply NatTrans.ext
      funext Z
      apply ConcreteCategory.hom_ext
      rintro ⟨a, f⟩
      exact (τ.naturality_apply (TypeCat.ofHom f) ⟨a, id⟩).trans
        (congrArg (S.obj.monad.map (TypeCat.ofHom f)) ((gen a).trans (e a)))
  obtain ⟨k, hk, hu⟩ := freeOn S (algebra S g)
  exact ⟨k, (iff' k).mp hk, fun l hl => hu l ((iff' l).mpr hl)⟩

end Silmaril.SSA.ResumptionModel.Proofs
