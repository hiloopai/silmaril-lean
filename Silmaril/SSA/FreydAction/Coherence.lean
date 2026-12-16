module

public import Silmaril.SSA.FreydAction.Defs
import Silmaril.Proofs.SSA.FreydAction.Coherence

/-! # Exact conditions for the unit and associativity laws -/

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

/-- Pure changes of the parameter commute with every computation. -/
theorem act_natural {R S : V} (g : R ⟶ S) (f : J.obj A ⟶ J.obj B) :
    J.map (g ▷ A) ≫ act J S f = act J R f ≫ J.map (g ▷ B) :=
  Proofs.act_natural J g f

/-- The action unit law tests precisely the chosen unit isomorphism. -/
theorem act_unit_iff :
    (∀ {A B : V} (f : J.obj A ⟶ J.obj B),
      act J (𝟙_ V) f ≫ J.map (λ_ B).hom = J.map (λ_ A).hom ≫ f) ↔ FreydCategory.CentralUnit J :=
  Proofs.act_unit_iff J

/-- Pointwise reduction to an exchange with the tensor comparison. -/
theorem assoc_square (R S : V) (f : J.obj A ⟶ J.obj B) :
    (act J (R ⊗ S) f ≫ J.map (α_ R S B).hom = J.map (α_ R S A).hom ≫ act J R (act J S f)) ↔
      (T R S).hom ▷ J.obj A ≫ J.obj (R ⊗ S) ◁ f =
        (J.obj R ⊗ J.obj S) ◁ f ≫ (T R S).hom ▷ J.obj B :=
  Proofs.assoc_square J R S f

/-- Action associativity for two fixed parameters tests both centrality squares. -/
theorem act_assoc_iff (R S : V) :
    (∀ {A B : V} (f : J.obj A ⟶ J.obj B),
      act J (R ⊗ S) f ≫ J.map (α_ R S B).hom = J.map (α_ R S A).hom ≫ act J R (act J S f)) ↔
      IsCentral (T R S).hom :=
  Proofs.act_assoc_iff J R S

/-- Krishnaswami’s symmetry formula recovers the native right whisker after transport. -/
theorem actRight_eq (f : J.obj A ⟶ J.obj B) (R : V) :
    actRight J f R =
      J.map (BraidedCategory.braiding A R).hom ≫ act J R f ≫ J.map (BraidedCategory.braiding R B).hom :=
  Proofs.actRight_eq J f R

/-- Central tensor comparisons already force the chosen unit comparison to
be central. Use the fact that every object, including the unit, is an image. -/
theorem centralUnit_of_tensor [CentralTensor J] : FreydCategory.CentralUnit J :=
  Proofs.centralUnit_of_tensor J

end SSA.FreydAction
