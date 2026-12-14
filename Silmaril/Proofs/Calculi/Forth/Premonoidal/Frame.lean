module

public import Silmaril.Calculi.Forth.Premonoidal.Defs

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Proofs
open Typed CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

universe u v u' v'
variable {A N P T : Type} {C : Type u} [Category.{v} C] [PremonoidalCategory C]
  {V : Type u'} [Category.{v'} V] {i j o : Shape T}

theorem frame_map [MonoidalCategory V] (L : Layout T V)
    (J : Functor V C) [J.StrongPremonoidal] (s : Shape T) (f : L.obj i ⟶ L.obj o) :
    (L.lift J).frame s (J.map f) =
      J.map ((L.split i s).hom ≫ L.obj s ◁ f ≫ (L.split o s).inv) := by
  unfold Layout.frame Layout.lift
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (J.obj _ ◁ J.map f),
    Functor.StrongPremonoidal.tensor_naturality_right]
  simp

variable [HasBinaryCoproducts C] [DistributiveTensor C]

theorem whisker_desc (Z : C) {X Y U : C} (f : X ⟶ U) (g : Y ⟶ U) :
    Z ◁ coprod.desc f g =
      (DistributiveTensor.leftIso Z X Y).inv ≫ coprod.desc (Z ◁ f) (Z ◁ g) := by
  rw [Iso.eq_inv_comp]
  apply coprod.hom_ext
  · simp [DistributiveTensor.leftIso, ← PremonoidalCategory.whiskerLeft_comp]
  · simp [DistributiveTensor.leftIso, ← PremonoidalCategory.whiskerLeft_comp]

end Silmaril.Calculi.Forth.Premonoidal.Proofs
