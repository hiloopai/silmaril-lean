module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.NativeModel.Thms

/-! # The `case` case of the native denotation

In the native LetCase Freyd model, contextual case analysis evaluates the
scrutinee once, keeps the environment, and dispatches with the native
inverse distributor and native copairing:

`caseWithContext J (s ≫ J (comparison)) l r = bind J s (δ⁻¹ ≫ case x l r)`
(`caseWithContext_native`).

Both sides evaluate `s` exactly once, through one `bind`, and give the same
preserved environment to the selected branch. The reusable calculations are:

- `extend_comp`, `bind_comp`: a computation after the scrutinee moves into the
  continuation, under the kept environment (`whiskerLeft_comp`);
- `whiskerLeft_coprodIso_leftIso_inv`: on values, the inverse of the
  canonical distributor, after the coproduct comparison, is the inverse
  native value distributor followed by the comparison;
- `map_valueCoprodIso_split`: the image of the value coproduct comparison,
  followed by the inverse coproduct comparison of `J`, is the computation
  comparison `coprodIso`;
- `coprodIso_hom_desc`: copairing on the chosen coproduct, precomposed with
  the comparison, is native copairing;
- `map_inv_valueDistributor`: the inverse value distributor is the native
  inverse distributor `let₂ x (case x₀ (inl (pair x₂ x₀)) (inr (pair x₂ x₀)))`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless (Derivation Tm)
open Silmaril.Isotope.LetIter.Semantics.Categorical (ctxObj boundObj envSnocIso)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical
  (extend splitMapCoprod caseWithContext)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "J" => valueInclusion (τ := τ) (Φ := Φ) pe

/-! ## Moving computations under the kept environment -/

theorem extend_comp {R A B : Value τ Φ pe} (f : R.obj ⟶ A.obj) (g : A.obj ⟶ B.obj) :
    extend J (f ≫ g) = extend J f ≫ R.obj ◁ g := by
  erw [extend_eq, extend_eq, PremonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

theorem bind_comp {R A B C : Value τ Φ pe} (f : R.obj ⟶ A.obj) (g : A.obj ⟶ B.obj)
    (k : (R ⊗ B).obj ⟶ C.obj) :
    LetIter.ProofRelevant.Semantics.Categorical.bind J (f ≫ g) k =
      LetIter.ProofRelevant.Semantics.Categorical.bind J f (R.obj ◁ g ≫ k) := by
  change extend J (f ≫ g) ≫ k = extend J f ≫ (R.obj ◁ g ≫ k)
  erw [extend_comp, Category.assoc]
  rfl

/-! ## The inverse distributor and the coproduct comparisons -/

theorem whiskerLeft_coprodIso_leftIso_inv (R X Y : Value τ Φ pe) :
    R ◁ (valueCoprodIso pe X Y).hom ≫ (DistributiveTensor.leftIso R X Y).inv =
      inv (valueDistributor pe R X Y) ≫ (valueCoprodIso pe (R ⊗ X) (R ⊗ Y)).hom := by
  rw [Iso.comp_inv_eq, DistributiveTensor.leftIso, asIso_hom, value_leftHom_eq]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, IsIso.inv_hom_id_assoc]

/-- Maps out of the native coproduct are determined by the injections. -/
theorem coprodObj_hom_ext {X Y Z : Obj τ Φ pe} {m m' : coprodObj pe X Y ⟶ Z}
    (hl : inlHom pe X Y ≫ m = inlHom pe X Y ≫ m') (hr : inrHom pe X Y ≫ m = inrHom pe X Y ≫ m') :
    m = m' := by
  rw [eq_descHom pe m, eq_descHom pe m', hl, hr]

theorem map_valueCoprodIso_split (X Y : Value τ Φ pe) :
    (valueInclusion pe).map (valueCoprodIso pe X Y).hom ≫ splitMapCoprod J X Y =
      (coprodIso pe X.obj Y.obj).hom := by
  have h : (valueInclusion pe).map (valueCoprodIso pe X Y).hom =
      (coprodIso pe X.obj Y.obj).hom ≫ coprodComparison J X Y := by
    apply coprodObj_hom_ext
    · exact (congrArg (valueInclusion pe).map (inlValue_valueCoprodIso_hom pe X Y)).trans
        ((inl_coprodComparison J X Y).symm.trans
          ((congrArg (· ≫ coprodComparison J X Y) (inlHom_coprodIso_hom pe X.obj Y.obj)).symm.trans
            (Category.assoc _ _ _)))
    · exact (congrArg (valueInclusion pe).map (inrValue_valueCoprodIso_hom pe X Y)).trans
        ((inr_coprodComparison J X Y).symm.trans
          ((congrArg (· ≫ coprodComparison J X Y) (inrHom_coprodIso_hom pe X.obj Y.obj)).symm.trans
            (Category.assoc _ _ _)))
  exact (congrArg (· ≫ splitMapCoprod J X Y) h).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (IsIso.hom_inv_id (coprodComparison J X Y))).trans (Category.comp_id _)))

theorem coprodIso_hom_desc {X Y Z : Obj τ Φ pe} (l : X ⟶ Z) (r : Y ⟶ Z) :
    (coprodIso pe X Y).hom ≫ coprod.desc l r = descHom pe l r := by
  rw [coprod_desc_eq, Iso.hom_inv_id_assoc]

theorem map_inv_valueDistributor (R X Y : Value τ Φ pe) :
    (valueInclusion pe).map (inv (valueDistributor pe R X Y)) =
      (nativeDistributor pe R.obj X.obj Y.obj).inv := by
  refine Iso.inv_ext' ?_
  rw [← valueDistributor_hom]
  exact congrArg InducedWideCategory.Hom.hom (IsIso.hom_inv_id (valueDistributor pe R X Y))

/-! ## Contextual case analysis -/

/-- **Contextual case analysis in the native model.** The scrutinee is
evaluated once; the kept environment is distributed natively into the
selected branch. -/
theorem caseWithContext_native {R X Y D : Value τ Φ pe} (s : R.obj ⟶ coprodObj pe X.obj Y.obj)
    (l : (R ⊗ X).obj ⟶ D.obj) (r : (R ⊗ Y).obj ⟶ D.obj) :
    caseWithContext J (s ≫ (valueInclusion pe).map (valueCoprodIso pe X Y).hom) l r =
      LetIter.ProofRelevant.Semantics.Categorical.bind J s
        ((nativeDistributor pe R.obj X.obj Y.obj).inv ≫ descHom pe l r) := by
  change LetIter.ProofRelevant.Semantics.Categorical.bind J
      (s ≫ (valueInclusion pe).map (valueCoprodIso pe X Y).hom)
      ((valueInclusion pe).map (DistributiveTensor.leftIso R X Y).inv ≫
        splitMapCoprod J (R ⊗ X) (R ⊗ Y) ≫ coprod.desc l r) = _
  rw [bind_comp]
  congr 1
  rw [whiskerLeft_comparison pe R (valueCoprodIso pe X Y).hom]
  change (valueInclusion pe).map (R ◁ (valueCoprodIso pe X Y).hom) ≫
    (valueInclusion pe).map (DistributiveTensor.leftIso R X Y).inv ≫ _ = _
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, whiskerLeft_coprodIso_leftIso_inv,
    CategoryTheory.Functor.map_comp, Category.assoc, ← Category.assoc _ (splitMapCoprod _ _ _),
    map_valueCoprodIso_split, coprodIso_hom_desc, map_inv_valueDistributor]
  rfl

variable {ν : Type} [DecidableEq ν]

local notation "M" => nativeTypeModel (τ := τ) (Φ := Φ) pe

/-- **The `case` derivation case.** -/
theorem denote_case {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {e : Tm ν Φ n}
    {l r : Tm ν Φ (n + 1)} {A B C : τ} (he : Derivation Φ Γ β e (coprod A B))
    (hl : Derivation Φ Γ (β.snoc A) l C) (hr : Derivation Φ Γ (β.snoc B) r C) :
    denote J M (.case he hl hr) =
      LetIter.ProofRelevant.Semantics.Categorical.bind J (denote J M he)
        ((nativeDistributor pe (LetIter.Semantics.Categorical.envObj M Γ β).obj ⟨A⟩ ⟨B⟩).inv ≫
          descHom pe ((valueInclusion pe).map (envSnocIso M Γ β A).hom ≫ denote J M hl)
            ((valueInclusion pe).map (envSnocIso M Γ β B).hom ≫ denote J M hr)) := by
  rw [denote]
  exact caseWithContext_native pe (R := LetIter.Semantics.Categorical.envObj M Γ β)
    (X := nativeObj pe A) (Y := nativeObj pe B) (D := nativeObj pe C) (denote J M he)
    ((valueInclusion pe).map (envSnocIso M Γ β A).hom ≫ denote J M hl)
    ((valueInclusion pe).map (envSnocIso M Γ β B).hom ≫ denote J M hr)

end Silmaril.Isotope.LetCase.Syntactic
