module

public import Silmaril.SSA.FreydAction.Comparison
import Silmaril.Proofs.SSA.FreydAction.Comparison

/-! # The exact model criterion and both Freyd round trips -/

@[expose] public section

namespace SSA.FreydAction

open CategoryTheory PremonoidalCategory
open scoped MonoidalCategory

universe u v s w t
variable {V : Type u} {C : Type s} [Category.{v} V] [Category.{w} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  {J : V ⥤ C} [FreydCategory J] {A B D : V}

local notation "T" => Functor.StrongPremonoidal.tensorIso (J := J)

open Limits
open SequentialFoundations (Computation includePure)

variable [Distributive V]

/-- All operations come back, including the copairing on arbitrary computations. -/
theorem roundTrip_eq (F : Freyd.{w} V) : roundTrip F = F :=
  Proofs.roundTrip_eq F

/-- Necessary and sufficient conditions for a comparison over the fixed base and chosen maps. -/
theorem representable_iff (J : V ⥤ C) [FreydCategory J] :
    (∃ F : Freyd.{w} V, Nonempty (Representation J F)) ↔
      CentralTensor J ∧ PreservesFiniteCoproducts J :=
  Proofs.representable_iff J

/-- Recover the computation category, with the original functor on values. -/
noncomputable def nativeEquivalence (J : V ⥤ C) [FreydCategory J]
    [CentralTensor J] [PreservesFiniteCoproducts J] :
    Computation (ofNative J) ≌ C :=
  (ofNativeRepresentation J).equivalence

namespace Representation

variable {F : Freyd.{t} V} (E : Representation J F)

include E in
theorem centralUnit : FreydCategory.CentralUnit J :=
  Proofs.centralUnit E

include E in
theorem centralTensor : CentralTensor J :=
  Proofs.centralTensor E

theorem map_copair [PreservesFiniteCoproducts J] (f : F.Hom A D) (g : F.Hom B D) :
    E.hom _ _ (F.copair f g) =
      BinaryCofan.IsColimit.desc (imageColimit J A B) (E.hom _ _ f) (E.hom _ _ g) :=
  Proofs.map_copair E f g

theorem map_actRight (f : F.Hom A B) (R : V) :
    E.hom _ _ (SequentialFoundations.actRight F f R) = actRight J (E.hom _ _ f) R :=
  Proofs.map_actRight E f R

/-- The inverse triangle over V is a natural isomorphism. -/
noncomputable def inverseOverBase : J ⋙ E.equivalence.inverse ≅ includePure F :=
  eqToIso E.inverseOverBase_eq

variable {X Y Z : Computation F}

@[reassoc] theorem tensor_naturality_right (X : Computation F) (f : Y ⟶ Z) :
    E.functor.obj X ◁ E.functor.map f ≫ (E.tensorIso X Z).hom =
      (E.tensorIso X Y).hom ≫ E.functor.map (X ◁ f) :=
  (tensor_act J X.val (E.hom _ _ f)).symm.trans
    (congrArg ((T X.val Y.val).hom ≫ ·) (E.map_act X.val f).symm)

@[reassoc] theorem tensor_naturality_left (f : X ⟶ Y) (Z : Computation F) :
    E.functor.map f ▷ E.functor.obj Z ≫ (E.tensorIso Y Z).hom =
      (E.tensorIso X Z).hom ≫ E.functor.map (f ▷ Z) :=
  (tensor_actRight J (E.hom _ _ f) Z.val).symm.trans
    (congrArg ((T X.val Z.val).hom ≫ ·) (E.map_actRight f Z.val).symm)

theorem tensor_central (X Y : Computation F) : IsCentral (E.tensorIso X Y).hom :=
  E.centralTensor.central X.val Y.val

theorem unit_central : IsCentral E.unitIso.hom := E.centralUnit.unit_central

/-- The comparison respects the associator, both unitors and the symmetry. -/
theorem associativity (X Y Z : Computation F) :
    (α_ (E.functor.obj X) (E.functor.obj Y) (E.functor.obj Z)).hom ≫
      E.functor.obj X ◁ (E.tensorIso Y Z).hom ≫ (E.tensorIso X (Y ⊗ Z)).hom =
    (E.tensorIso X Y).hom ▷ E.functor.obj Z ≫ (E.tensorIso (X ⊗ Y) Z).hom ≫
      E.functor.map (α_ X Y Z).hom := by
  have h := Functor.StrongPremonoidal.associativity (J := J) X.val Y.val Z.val
  rw [← E.map_pure] at h
  exact h

theorem left_unitality (X : Computation F) :
    E.unitIso.hom ▷ E.functor.obj X ≫ (E.tensorIso (𝟙_ _) X).hom ≫ E.functor.map (λ_ X).hom =
      (λ_ (E.functor.obj X)).hom := by
  have h := Functor.StrongPremonoidal.left_unitality (J := J) X.val
  rw [← E.map_pure] at h
  exact h

theorem right_unitality (X : Computation F) :
    E.functor.obj X ◁ E.unitIso.hom ≫ (E.tensorIso X (𝟙_ _)).hom ≫ E.functor.map (ρ_ X).hom =
      (ρ_ (E.functor.obj X)).hom := by
  have h := Functor.StrongPremonoidal.right_unitality (J := J) X.val
  rw [← E.map_pure] at h
  exact h

theorem braiding (X Y : Computation F) :
    (E.tensorIso X Y).hom ≫ E.functor.map (BraidedPremonoidalCategory.braiding X Y).hom =
      (BraidedPremonoidalCategory.braiding (E.functor.obj X) (E.functor.obj Y)).hom ≫
        (E.tensorIso Y X).hom := by
  have h := Functor.StrongSymmetricPremonoidal.braiding (J := J) X.val Y.val
  rw [← E.map_pure] at h
  exact h

end Representation
end SSA.FreydAction
