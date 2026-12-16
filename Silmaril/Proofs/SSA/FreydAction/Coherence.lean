module

public import Silmaril.SSA.FreydAction.Defs

@[expose] public section

namespace SSA.FreydAction

open CategoryTheory PremonoidalCategory
open scoped MonoidalCategory

universe u v s w
variable {V : Type u} {C : Type s} [Category.{v} V] [Category.{w} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  (J : V ⥤ C) [FreydCategory J] {A B D : V}

local notation "T" => Functor.StrongPremonoidal.tensorIso (J := J)
local notation "U" => Functor.StrongPremonoidal.unitIso (J := J)

namespace Proofs

open Functor.StrongPremonoidal
open Category (assoc)

theorem act_natural {R S : V} (g : R ⟶ S) (f : J.obj A ⟶ J.obj B) :
    J.map (g ▷ A) ≫ act J S f = act J R f ≫ J.map (g ▷ B) := by
  have h : J.map g ▷ J.obj A ≫ J.obj S ◁ f = J.obj R ◁ f ≫ J.map g ▷ J.obj B :=
    (FreydCategory.image_central J g).1 f
  apply (cancel_epi (T R A).hom).1
  rw [← assoc, ← tensor_naturality_left, assoc, tensor_act, tensor_act_assoc,
    ← tensor_naturality_left, ← assoc, h, assoc]

theorem act_unit_iff :
    (∀ {A B : V} (f : J.obj A ⟶ J.obj B),
      act J (𝟙_ V) f ≫ J.map (λ_ B).hom = J.map (λ_ A).hom ≫ f) ↔ FreydCategory.CentralUnit J := by
  simpa only [act, assoc, CartesianMonoidalCategory.leftUnitor_hom] using
    (FreydCategory.centralUnit_iff_whiskerLeft_snd_at_unit J).symm

/-- The large associativity diagram reduces to a single exchange square. -/
theorem assoc_square (R S : V) (f : J.obj A ⟶ J.obj B) :
    (act J (R ⊗ S) f ≫ J.map (α_ R S B).hom = J.map (α_ R S A).hom ≫ act J R (act J S f)) ↔
      (T R S).hom ▷ J.obj A ≫ J.obj (R ⊗ S) ◁ f =
        (J.obj R ⊗ J.obj S) ◁ f ≫ (T R S).hom ▷ J.obj B := by
  let i := (whiskerRightIso (T R S) (J.obj A)).trans (T (R ⊗ S) A)
  let o := (T (R ⊗ S) B).trans (J.mapIso (α_ R S B))
  have hl : i.hom ≫ act J (R ⊗ S) f ≫ J.map (α_ R S B).hom =
      ((T R S).hom ▷ J.obj A ≫ J.obj (R ⊗ S) ◁ f) ≫ o.hom := by
    dsimp [i, o, whiskerRightIso]
    simp only [assoc, tensor_act_assoc]
  have hr : i.hom ≫ J.map (α_ R S A).hom ≫ act J R (act J S f) =
      ((J.obj R ⊗ J.obj S) ◁ f ≫ (T R S).hom ▷ J.obj B) ≫ o.hom := by
    dsimp [i, o, whiskerRightIso]
    rw [← assoc, assoc ((T R S).hom ▷ J.obj A), ← associativity]
    simp only [assoc, tensor_act]
    rw [← whiskerLeft_comp_assoc, tensor_act, whiskerLeft_comp_assoc,
      ← associator_naturality_right_assoc, associativity]
  rw [← cancel_epi i.hom, hl, hr, cancel_mono o.hom]

/-- Symmetry gives the other slot. Object surjectivity allows tests on the image. -/
private theorem central_of_image {X Y : C} (a : X ⟶ Y)
    (h : ∀ {A B : V} (f : J.obj A ⟶ J.obj B),
      a ▷ J.obj A ≫ Y ◁ f = X ◁ f ≫ a ▷ J.obj B) : IsCentral a := by
  have square {M N : C} (f : M ⟶ N) : a ▷ M ≫ Y ◁ f = X ◁ f ≫ a ▷ N := by
    obtain ⟨A, rfl⟩ := (FreydCategory.obj_bijective (J := J)).2 M
    obtain ⟨B, rfl⟩ := (FreydCategory.obj_bijective (J := J)).2 N
    exact h f
  refine ⟨@square, ?_⟩
  intro M N f
  change f ▷ X ≫ N ◁ a = M ◁ a ≫ f ▷ Y
  apply (cancel_mono (BraidedPremonoidalCategory.braiding N Y).hom).1
  simp only [assoc, BraidedPremonoidalCategory.naturality_right, BraidedPremonoidalCategory.naturality_left,
    BraidedPremonoidalCategory.naturality_right_assoc, BraidedPremonoidalCategory.naturality_left_assoc, square f]

theorem act_assoc_iff (R S : V) :
    (∀ {A B : V} (f : J.obj A ⟶ J.obj B),
      act J (R ⊗ S) f ≫ J.map (α_ R S B).hom = J.map (α_ R S A).hom ≫ act J R (act J S f)) ↔
      IsCentral (T R S).hom :=
  ⟨fun h => central_of_image J _ (fun f => (assoc_square J R S f).1 (h f)),
    fun h {A B} f => (assoc_square J (A := A) (B := B) R S f).2 (h.1 f)⟩

theorem actRight_eq (f : J.obj A ⟶ J.obj B) (R : V) :
    actRight J f R =
      J.map (BraidedCategory.braiding A R).hom ≫ act J R f ≫ J.map (BraidedCategory.braiding R B).hom := by
  apply (cancel_epi (T A R).hom).1
  rw [tensor_actRight, ← assoc, Functor.StrongSymmetricPremonoidal.braiding, assoc,
    tensor_act_assoc, Functor.StrongSymmetricPremonoidal.braiding,
    ← BraidedPremonoidalCategory.naturality_left_assoc, SymmetricPremonoidalCategory.symmetry_assoc]

/-- Unitality expresses every right whisker of the unit comparison using
the tensor comparisons and central maps. Test at the native unit. -/
theorem centralUnit_of_tensor [CentralTensor J] : FreydCategory.CentralUnit J := by
  have h (X : V) : IsCentral ((U).hom ▷ J.obj X) := by
    let e := (T (𝟙_ V) X).trans (J.mapIso (λ_ X))
    have he : IsCentral e.hom :=
      (CentralTensor.central _ _).comp (FreydCategory.image_central J (λ_ X).hom)
    have hu : (U).hom ▷ J.obj X ≫ e.hom = (λ_ (J.obj X)).hom :=
      left_unitality (J := J) X
    rw [← (Iso.comp_inv_eq e).2 hu.symm]
    exact (leftUnitor_central _).comp (IsCentral.inv e he)
  obtain ⟨X, hX⟩ := (FreydCategory.obj_bijective (J := J)).2 (𝟙_ C)
  have hW := h X
  rw [hX] at hW
  constructor
  have hu := rightUnitor_naturality (U).hom
  rw [← (Iso.inv_comp_eq (ρ_ (𝟙_ C))).2 hu]
  exact (IsCentral.inv _ (rightUnitor_central _)).comp (hW.comp (rightUnitor_central _))

end Proofs
end SSA.FreydAction
