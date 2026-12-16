module

public import Silmaril.SSA.SequentialFoundations.Coproducts.Thms
public import Silmaril.Semantics.Categories.Freyd.CentralUnit.Thms

/-!
# Recovering the action from a symmetric premonoidal Freyd category

**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/Cat/Freyd.lean` and
`notes/proofs.md` §1.3. See `NOTICES/KrishnaswamiSSA`. This new Silmaril
comparison works with the actual tensor and unit isomorphisms of the
native functor, including nonidentity choices.
-/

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

/-- The tensor comparisons exchange with all computations, in both slots.
This depends on the chosen Freyd structure, just as `FreydCategory.CentralUnit` does. -/
class CentralTensor : Prop where
  central (R S : V) : IsCentral (T R S).hom

/-- Whisker in the computation category between the two chosen interfaces. -/
def act (R : V) (f : J.obj A ⟶ J.obj B) : J.obj (R ⊗ A) ⟶ J.obj (R ⊗ B) :=
  (T R A).inv ≫ J.obj R ◁ f ≫ (T R B).hom

/-- Transport right whiskering through the same interfaces. -/
def actRight (f : J.obj A ⟶ J.obj B) (R : V) : J.obj (A ⊗ R) ⟶ J.obj (B ⊗ R) :=
  (T A R).inv ≫ f ▷ J.obj R ≫ (T B R).hom

@[reassoc] theorem tensor_act (R : V) (f : J.obj A ⟶ J.obj B) :
    (T R A).hom ≫ act J R f = J.obj R ◁ f ≫ (T R B).hom := by simp [act]

@[reassoc] theorem tensor_actRight (f : J.obj A ⟶ J.obj B) (R : V) :
    (T A R).hom ≫ actRight J f R = f ▷ J.obj R ≫ (T B R).hom := by simp [actRight]

@[simp] theorem act_id (R A : V) : act J R (𝟙 (J.obj A)) = 𝟙 _ := by simp [act]

theorem act_comp (R : V) (f : J.obj A ⟶ J.obj B) (g : J.obj B ⟶ J.obj D) :
    act J R (f ≫ g) = act J R f ≫ act J R g := by
  simp [act, PremonoidalCategory.whiskerLeft_comp]

theorem act_map (R : V) (f : A ⟶ B) : act J R (J.map f) = J.map (R ◁ f) := by
  simp [act, Functor.StrongPremonoidal.tensor_naturality_right]

end SSA.FreydAction
