module

public import Silmaril.SSA.FreydAction.RoundTrip
import Silmaril.Proofs.SSA.FreydAction.Center

/-! # The comparison preserves each evaluation order and detects central computations -/

@[expose] public section

namespace SSA.FreydAction

open CategoryTheory PremonoidalCategory
open scoped MonoidalCategory

universe u v s w t
variable {V : Type u} {C : Type s} [Category.{v} V] [Category.{w} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  {J : V ⥤ C} [FreydCategory J]

open SequentialFoundations (Computation)

/-- Equality transports are central even when the tensor is only premonoidal. -/
theorem central_eqToHom {K : Type s} [Category.{w} K] [PremonoidalCategory K]
    {X Y : K} (h : X = Y) : IsCentral (eqToHom h) := by
  subst Y
  exact isCentral_id _

theorem CentralTensor.of_eqToIso (h : ∀ X Y, J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y))
    (hc : ∀ X Y, Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso (h X Y)) :
    CentralTensor J :=
  ⟨fun X Y => by rw [hc]; exact central_eqToHom (h X Y)⟩

theorem kleisliCentralTensor (M : Monad V) [M.Strong] :
    CentralTensor (Kleisli.Adjunction.toKleisli M) :=
  ⟨fun _ _ => isCentral_id _⟩

namespace Representation

variable [Distributive V] {F : Freyd.{t} V} (E : Representation J F)
  {X Y Z W : Computation F}

theorem leftTensor_map (f : X ⟶ Y) (g : Z ⟶ W) :
    leftTensor (E.functor.map f) (E.functor.map g) ≫ (E.tensorIso Y W).hom =
      (E.tensorIso X Z).hom ≫ E.functor.map (leftTensor f g) :=
  Proofs.leftTensor_map E f g

theorem rightTensor_map (f : X ⟶ Y) (g : Z ⟶ W) :
    rightTensor (E.functor.map f) (E.functor.map g) ≫ (E.tensorIso Y W).hom =
      (E.tensorIso X Z).hom ≫ E.functor.map (rightTensor f g) :=
  Proofs.rightTensor_map E f g

theorem exchange_iff (f : X ⟶ Y) (g : Z ⟶ W) :
    leftTensor (E.functor.map f) (E.functor.map g) = rightTensor (E.functor.map f) (E.functor.map g) ↔
      leftTensor f g = rightTensor f g :=
  Proofs.exchange_iff E f g

theorem central_iff (f : X ⟶ Y) : IsCentral (E.functor.map f) ↔ IsCentral f :=
  Proofs.central_iff E f

/-- The categorical round trips use central comparison arrows as well. -/
theorem unit_app_central (X : Computation F) : IsCentral (E.equivalence.unitIso.hom.app X) := by
  change IsCentral ((eqToHom E.isomorphism.unit_eq).app X)
  rw [eqToHom_app]
  exact central_eqToHom _

theorem counit_app_central (Y : C) : IsCentral (E.equivalence.counitIso.hom.app Y) := by
  change IsCentral ((eqToHom E.isomorphism.counit_eq).app Y)
  rw [eqToHom_app]
  exact central_eqToHom _

end Representation
end SSA.FreydAction
