module

public import Silmaril.Semantics.Categories.Duoidal.Bridges.Freyd.Defs
public import Silmaril.Semantics.Categories.Premonoidal.Interchange.Thms

public section

namespace CategoryTheory.FreydCategory.OrderedParallel.Proofs

open scoped MonoidalCategory PremonoidalCategory

universe u v u' v'

variable {V : Type u} {C : Type v} [Category.{u'} V] [Category.{v'} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [∀ X Y : C, Preorder (X ⟶ Y)]
  {J : V ⥤ C} [FreydCategory J] (P : OrderedParallel J)

local notation "e" => Functor.StrongPremonoidal.tensorIso (J := J)

private theorem leftSchedule_eq {X Y A B : V}
    (f : J.obj X ⟶ J.obj Y) (g : J.obj A ⟶ J.obj B) :
    P.tensor f (𝟙 (J.obj A)) ≫ P.tensor (𝟙 (J.obj Y)) g = leftSchedule f g := by
  simp only [P.whiskerLeft, P.whiskerRight, Category.assoc, Iso.hom_inv_id_assoc,
    leftSchedule, PremonoidalCategory.leftTensor]

private theorem rightSchedule_eq {X Y A B : V}
    (f : J.obj X ⟶ J.obj Y) (g : J.obj A ⟶ J.obj B) :
    P.tensor (𝟙 (J.obj X)) g ≫ P.tensor f (𝟙 (J.obj B)) = rightSchedule f g := by
  simp only [P.whiskerLeft, P.whiskerRight, Category.assoc, Iso.hom_inv_id_assoc,
    rightSchedule, PremonoidalCategory.rightTensor]

theorem schedules_le {X Y A B : V} (f : J.obj X ⟶ J.obj Y) (g : J.obj A ⟶ J.obj B) :
    leftSchedule f g ≤ P.tensor f g ∧ rightSchedule f g ≤ P.tensor f g := by
  constructor
  · simpa only [leftSchedule_eq, Category.comp_id, Category.id_comp] using
      P.lax_comp f (𝟙 (J.obj A)) (𝟙 (J.obj Y)) g
  · simpa only [rightSchedule_eq, Category.comp_id, Category.id_comp] using
      P.lax_comp (𝟙 (J.obj X)) g f (𝟙 (J.obj B))

omit [SymmetricPremonoidalCategory C] [∀ X Y : C, Preorder (X ⟶ Y)] in
private theorem leftTensor_comp {X Y Z A B D : C}
    (f : X ⟶ Y) (g : A ⟶ B) (h : Y ⟶ Z) (k : B ⟶ D)
    (exchange : h ⋉ g = h ⋊ g) :
    (f ⋉ g) ≫ (h ⋉ k) = (f ≫ h) ⋉ (g ≫ k) := by
  have swap := congrArg (fun q => q ≫ Z ◁ k) exchange
  simp only [PremonoidalCategory.leftTensor, PremonoidalCategory.rightTensor, Category.assoc]
    at swap
  simp only [PremonoidalCategory.leftTensor, PremonoidalCategory.comp_whiskerRight,
    PremonoidalCategory.whiskerLeft_comp, Category.assoc, ← swap]

theorem exact_iff_schedules {P : OrderedParallel J} :
    ExactExchange P ↔
      ∀ {X Y A B : V} (f : J.obj X ⟶ J.obj Y) (g : J.obj A ⟶ J.obj B),
        leftSchedule f g = P.tensor f g ∧ rightSchedule f g = P.tensor f g := by
  constructor
  · intro exactComp X Y A B f g
    constructor
    · simpa only [leftSchedule_eq, Category.comp_id, Category.id_comp] using
        exactComp f (𝟙 (J.obj A)) (𝟙 (J.obj Y)) g
    · simpa only [rightSchedule_eq, Category.comp_id, Category.id_comp] using
        exactComp (𝟙 (J.obj X)) g f (𝟙 (J.obj B))
  · intro tight X Y Z A B D f g h k
    have hs : leftSchedule h g = rightSchedule h g := (tight h g).1.trans (tight h g).2.symm
    have swap : h ⋉ g = h ⋊ g := by
      apply (cancel_mono (e Z B).hom).1
      apply (cancel_epi (e Y A).inv).1
      simpa only [leftSchedule, rightSchedule] using hs
    rw [← (tight f g).1, ← (tight h k).1, ← (tight (f ≫ h) (g ≫ k)).1]
    simp only [leftSchedule, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (f ⋉ g), leftTensor_comp f g h k swap]

theorem exact_of_bifunctorial {P : OrderedParallel J}
    (interchange : ∀ {X Y Z A B D : C} (f : X ⟶ Y) (h : Y ⟶ Z)
      (g : A ⟶ B) (k : B ⟶ D), (f ⊗ₘ g) ≫ (h ⊗ₘ k) = (f ≫ h) ⊗ₘ (g ≫ k))
    (tight : ∀ {X Y A B : V} (f : J.obj X ⟶ J.obj Y) (g : J.obj A ⟶ J.obj B),
      leftSchedule f g = P.tensor f g) : ExactExchange P := by
  apply exact_iff_schedules.mpr
  intro X Y A B f g
  have swap := PremonoidalCategory.leftTensor_eq_rightTensor_of_interchange interchange f g
  exact ⟨tight f g, by simpa only [leftSchedule, rightSchedule, swap] using tight f g⟩

end CategoryTheory.FreydCategory.OrderedParallel.Proofs
