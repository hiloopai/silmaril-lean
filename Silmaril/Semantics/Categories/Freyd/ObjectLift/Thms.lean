module

public import Silmaril.Semantics.Categories.Freyd.ObjectLift.Defs
import Silmaril.Proofs.Semantics.Categories.Freyd.ObjectLift.Transport

/-! # Distributivity and Elgot iteration under the object lift -/

@[expose] public section

namespace CategoryTheory.FreydCategory.ObjectLift

open Limits
open scoped MonoidalCategory

universe v₁ v₂ u₁ u₂ w

attribute [local instance] uliftCategory finiteCoproducts

section
variable {D : Type u₂} [Category.{v₂} D] [HasFiniteCoproducts D]

attribute [local instance] monoidal in
theorem monoidalDistributive [MonoidalCategory D] [DistributiveTensor D] :
    DistributiveTensor (ULift.{w} D) :=
  Silmaril.Proofs.Semantics.Categories.Freyd.ObjectLift.distributive
    MonoidalCategory.whiskerLeft_id MonoidalCategory.whiskerLeft_comp

attribute [local instance] premonoidal in
theorem premonoidalDistributive [PremonoidalCategory D] [DistributivePremonoidalCategory D] :
    DistributivePremonoidalCategory (ULift.{w} D) :=
  { toDistributiveTensor := Silmaril.Proofs.Semantics.Categories.Freyd.ObjectLift.distributive
      PremonoidalCategory.whiskerLeft_id PremonoidalCategory.whiskerLeft_comp }

attribute [local instance] iteration in
theorem elgot [Iteration D] [ElgotCategory D] : ElgotCategory (ULift.{w} D) :=
  Silmaril.Proofs.Semantics.Categories.Freyd.ObjectLift.elgot

end

attribute [local instance] cartesian symmetric premonoidal symmetricPremonoidal
  monoidalDistributive premonoidalDistributive iteration elgot

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C]

/-- Lift the strong Elgot Freyd structure with the original comparisons and
iteration transported along the computation coproduct comparison. -/
@[instance_reducible]
noncomputable def strongElgot (J : V ⥤ C) [StrongElgotFreydCategory J] :
    StrongElgotFreydCategory (functor.{v₁, v₂, u₁, u₂, w} J) where
  toFreydCategory := freyd J
  preservesFiniteCoproducts := preservesFiniteCoproducts J
  uniformity f g h comm := by
    exact Silmaril.Proofs.Semantics.Categories.Freyd.ObjectLift.uniformity J
      (ElgotFreydCategory.uniformity (J := J)) f g h comm
  iterate_whiskerLeft Z f := by
    exact Silmaril.Proofs.Semantics.Categories.Freyd.ObjectLift.iterate_whiskerLeft
      (fun W {X Y} g => StrongElgotFreydCategory.strength J (X := X) (Y := Y) W g) Z f

end CategoryTheory.FreydCategory.ObjectLift
