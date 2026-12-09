module

public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Loop.Defs

/-! # Proofs: the one-header loop square and its monotonicity -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Semantics.Categorical
open LetIter.Semantics.Categorical (TypeModel InstructionModel)
open LetIter.Semantics.Categorical.Ordered (Laws)
open LetIter.ProofRelevant.Semantics.Categorical (caseWithContext contextualLoop)

universe u v x y h k


variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {V : Type x} {C : Type y} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

omit [HasTy Φ τ] [InstructionModel J M Φ] [SymmetricCategory V] [PremonoidalCategory C]
  [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C] [DistributiveTensor V]
  [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C] [StrongElgotFreydCategory J] in
theorem loopCollective_spec {Γ : VCtx τ} {A : τ} {L : LCtx τ}
    (body : J.obj (ctxObj M (A :: Γ)) ⟶ J.obj (labelObj M (A :: L))) :
    CollectiveDenotes J M Γ (fun _ : Fin 1 => A) L (fun _ => body) (loopCollective J M body) := by
  refine ⟨fun i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have i : finiteLabelInject M (fun _ : Fin 1 => A) 0 ≫ Sigma.desc (fun _ : Fin 1 => 𝟙 (M.obj A)) = 𝟙 _ := by
    simp only [finiteLabelInject]
    erw [Sigma.ι_comp_desc]
  have e : J.map ((𝟙 (ctxObj M Γ)) ⊗ₘ finiteLabelInject M (fun _ : Fin 1 => A) 0) ≫
      J.map ((𝟙 (ctxObj M Γ)) ⊗ₘ Sigma.desc (fun _ : Fin 1 => 𝟙 (M.obj A))) = 𝟙 _ := by
    rw [← J.map_comp]
    erw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, i,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, J.map_id]
  unfold loopCollective
  erw [← Category.assoc, e, Category.id_comp]

variable [RegionTypingCoherent (Φ := Φ) J M]

/-- **The one-header loop square.** -/
theorem loop_denote_proof {Γ : VCtx τ} {A : τ} {L : LCtx τ} {entry body : Region Φ}
    (he : Region.HasType Γ entry (List.ofFn (fun _ : Fin 1 => A) ++ L))
    (hb : Region.HasType (A :: Γ) body (A :: L)) :
    denoteRegion J M (.cfg (fun _ : Fin 1 => A) he (fun _ => hb)) =
      caseWithContext J (denoteRegion J M he ≫ J.map (labelAppendSplit M [A] L))
        (J.map (CartesianMonoidalCategory.snd _ _))
        (contextualLoop J (J.map ((𝟙 (ctxObj M Γ)) ⊗ₘ labelObjToFinite M (fun _ : Fin 1 => A)) ≫
          loopCollective J M (denoteRegion J M hb) ≫ J.map (labelAppendSplit M [A] L))) :=
  (RegionDenotes.cfg he (fun _ => hb) (denoteRegion_spec J M he) (fun _ => denoteRegion_spec J M hb)
    (loopCollective_spec J M (denoteRegion J M hb))).eq_denote.symm

/-- **Monotonicity of the one-header loop in its body**, from the order laws
(iteration monotonicity `Laws.iterate_mono`, through `contextualLoop_mono`). -/
theorem loop_mono_proof [∀ X Y : C, Preorder (X ⟶ Y)] (laws : Laws C) {Γ : VCtx τ} {A : τ} {L : LCtx τ}
    {entry body body' : Region Φ}
    (he : Region.HasType Γ entry (List.ofFn (fun _ : Fin 1 => A) ++ L))
    (hb : Region.HasType (A :: Γ) body (A :: L)) (hb' : Region.HasType (A :: Γ) body' (A :: L))
    (hle : denoteRegion J M hb ≤ denoteRegion J M hb') :
    denoteRegion J M (.cfg (fun _ : Fin 1 => A) he (fun _ => hb)) ≤
      denoteRegion J M (.cfg (fun _ : Fin 1 => A) he (fun _ => hb')) := by
  rw [loop_denote_proof J M he hb, loop_denote_proof J M he hb']
  refine LetIter.Semantics.Categorical.Ordered.caseWithContext_mono J laws le_rfl le_rfl
    (LetIter.Semantics.Categorical.Ordered.contextualLoop_mono J laws ?_)
  exact laws.comp_mono le_rfl (laws.comp_mono (by unfold loopCollective; exact laws.comp_mono le_rfl hle) le_rfl)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
