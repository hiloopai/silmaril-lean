module

public import Silmaril.SSA.FreydAction.Base
public import Silmaril.SSA.Isotope.LetIter.Categorical.Thms

/-! # Agreement with native context retention, sequencing and case analysis -/

public section

namespace SSA.FreydAction

open CategoryTheory Limits PremonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical
  (retainLeft duplicate bind splitMapCoprod caseWithContext)

universe u v s w
variable {V : Type u} {C : Type s} [Category.{v} V] [Category.{w} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  (J : V ⥤ C) {R A B D : V}

section Action

variable [FreydCategory J]

theorem act_eq_retainLeft (R : V) (f : J.obj A ⟶ J.obj B) :
    act J R f = retainLeft J (R := R) f := by
  have h : leftTensor (𝟙 (J.obj R)) f = J.obj R ◁ f := by simp [leftTensor]
  exact congrArg (fun k => (Functor.StrongPremonoidal.tensorIso (J := J) R A).inv ≫
    k ≫ (Functor.StrongPremonoidal.tensorIso (J := J) R B).hom) h.symm

/-- The indexed bind of the extracted model is exactly native sequencing. -/
theorem bind_eq [Distributive V] [CentralTensor J] [PreservesFiniteCoproducts J]
    (f : J.obj R ⟶ J.obj A) (g : J.obj (R ⊗ A) ⟶ J.obj B) :
    (ofNative J).bind f g = bind J f g := by
  change J.map (duplicate R) ≫ act J R f ≫ g = _
  rw [act_eq_retainLeft]
  exact (Category.assoc _ _ _).symm

end Action

variable [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [DistributiveFreydCategory J]

attribute [local instance] nativeBase

omit [SymmetricCategory V] in
theorem distl_eq (R A B : V) :
    Distributive.distl R A B = (DistributiveTensor.leftIso R A B).inv := by
  change (DistributiveTensor.leftIso R A B).inv ≫ coprod.desc coprod.inl coprod.inr = _
  have h : coprod.desc coprod.inl coprod.inr = 𝟙 ((R ⊗ A) ⨿ (R ⊗ B)) := by simp
  rw [h, Category.comp_id]

theorem imageSumIso_eq_split (A B : V) :
    (imageSumIso J A B).hom = splitMapCoprod J A B := by
  apply (cancel_epi (coprodComparison J A B)).1
  rw [show coprodComparison J A B ≫ splitMapCoprod J A B = 𝟙 _ from IsIso.hom_inv_id _]
  exact coprod.hom_ext (by simp; exact imageSumIso_inl J A B) (by simp; exact imageSumIso_inr J A B)

theorem case_eq [CentralTensor J] (l : J.obj (R ⊗ A) ⟶ J.obj D) (r : J.obj (R ⊗ B) ⟶ J.obj D) :
    (ofNative J).case l r = J.map (DistributiveTensor.leftIso R A B).inv ≫
      splitMapCoprod J (R ⊗ A) (R ⊗ B) ≫ coprod.desc l r := by
  change J.map (Distributive.distl R A B) ≫ BinaryCofan.IsColimit.desc (imageColimit J _ _) l r = _
  rw [distl_eq, image_desc, imageSumIso_eq_split]

/-- The indexed case consumes a retained context. Sequencing it with
the scrutinee recovers the entire native case, including the split. -/
theorem bind_case_eq [CentralTensor J] (f : J.obj R ⟶ J.obj (A ⨿ B))
    (l : J.obj (R ⊗ A) ⟶ J.obj D) (r : J.obj (R ⊗ B) ⟶ J.obj D) :
    (ofNative J).bind f ((ofNative J).case l r) = caseWithContext J f l r :=
  (bind_eq J f _).trans (congrArg (bind J f) (case_eq J l r))

end SSA.FreydAction
