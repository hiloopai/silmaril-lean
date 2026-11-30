module

public import Silmaril.Calculi.Duoidal.Model
public import Silmaril.Semantics.Categories.Duoidal.Thms

/-! # Categorical models of the duoidal calculus

The adapters keep the underlying objects, morphisms, and hom orders. The two
monoidal structures are passed explicitly, so they may differ on one category.
-/

@[expose] public section

namespace Silmaril.Calculi.Duoidal.Categorical

open CategoryTheory
open Silmaril.Semantics.Categories.Duoidal (Structure Pos)

universe u v

variable {C : Type u} [CategoryTheory.Category.{v} C]

/-- Use the ambient category's homs and diagrammatic composition. -/
def category : Category.{u, v} C where
  Hom X Y := X ⟶ Y
  id X := 𝟙 X
  comp f g := f ≫ g
  id_comp := CategoryTheory.Category.id_comp
  comp_id := CategoryTheory.Category.comp_id
  comp_assoc := CategoryTheory.Category.assoc

/-- Use both directions of a mathlib isomorphism unchanged. -/
def iso {X Y : C} (e : X ≅ Y) : Iso category X Y where
  hom := e.hom
  inv := e.inv
  hom_inv := e.hom_inv_id
  inv_hom := e.inv_hom_id

/-- Adapt a specified monoidal structure using its tensor on objects and morphisms. -/
def monoidal (M : MonoidalCategory C) : Monoidal (category (C := C)) where
  obj := M.tensorObj
  unit := M.tensorUnit
  map := M.tensorHom
  map_id := M.id_tensorHom_id
  map_comp f g h k := (M.tensorHom_comp_tensorHom f h g k).symm
  assoc X Y Z := iso (M.associator X Y Z)
  leftUnitor X := iso (M.leftUnitor X)
  rightUnitor X := iso (M.rightUnitor X)
  assoc_natural := M.associator_naturality
  leftUnitor_natural {A B} f := by
    simpa only [category, iso, @MonoidalCategory.id_tensorHom C _ M M.tensorUnit A B f] using
      M.leftUnitor_naturality f
  rightUnitor_natural {A B} f := by
    simpa only [category, iso, @MonoidalCategory.tensorHom_id C _ M A B f M.tensorUnit] using
      M.rightUnitor_naturality f
  triangle X Y := by
    simpa only [category, iso, @MonoidalCategory.id_tensorHom C _ M,
      @MonoidalCategory.tensorHom_id C _ M] using M.triangle X Y
  pentagon W X Y Z := by
    simpa only [category, iso, @MonoidalCategory.id_tensorHom C _ M,
      @MonoidalCategory.tensorHom_id C _ M] using (M.pentagon W X Y Z).symm

variable {seq par : MonoidalCategory C}

/-- Interpret the calculus using the four comparisons and coherence of a categorical
duoidal structure. -/
def model (D : Structure seq par) : Model.{u, v} C where
  category := category
  seq := monoidal seq
  par := monoidal par
  duoidal :=
    { chi := D.χ
      mu := D.μ
      delta := D.δ
      u := D.u
      chi_natural := D.χ_natural
      chi_assoc := D.χ_seq_assoc
      chi_leftUnit := D.χ_seq_leftUnit
      chi_rightUnit := D.χ_seq_rightUnit
      mu_assoc := D.μ_assoc
      mu_leftUnit := D.μ_leftUnit
      mu_rightUnit := D.μ_rightUnit
      par_assoc_binary := D.χ_par_assoc
      par_assoc_nullary := D.δ_assoc
      par_leftUnitor_binary := D.χ_par_leftUnitor
      par_leftUnitor_nullary := D.δ_leftCounit
      par_rightUnitor_binary := D.χ_par_rightUnitor
      par_rightUnitor_nullary := D.δ_rightCounit }

/-- The calculus refinement relation uses the chosen partial order on each
categorical hom. -/
def posModel [∀ X Y : C, PartialOrder (X ⟶ Y)] (D : Structure seq par)
    (P : Pos seq par) : PosModel.{u, v} C where
  toModel := model D
  le {X Y} f g := (show X ⟶ Y from f) ≤ g
  le_refl _ := le_rfl
  le_trans := le_trans
  le_antisymm := le_antisymm
  comp_mono := P.comp_mono
  seq_mono := P.seq_mono
  par_mono := P.par_mono

end Silmaril.Calculi.Duoidal.Categorical
