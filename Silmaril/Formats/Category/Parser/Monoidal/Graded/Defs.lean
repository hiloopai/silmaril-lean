module

public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Silmaril.Formats.Category.Parser.Defs

/-! The tensor meets the retention grades. The top-graded monoidal unit need
not receive a discard arrow, so the explicit graded discard targets bottom. -/

@[expose] public section

namespace Silmaril.Formats.Graded

open CategoryTheory MonoidalCategory
variable {R : Type} {C : Type 1} [Category C] [MonoidalCategory C]

section Tensor
variable [SemilatticeInf R] [OrderTop R]

def tensor (X Y : Graded R C) : Graded R C := ⟨X.base ⊗ Y.base, X.grade ⊓ Y.grade⟩

def tensorMap {X Y U V : Graded R C} (f : X ⟶ Y) (g : U ⟶ V) : tensor X U ⟶ tensor Y V :=
  ⟨f.hom ⊗ₘ g.hom, inf_le_inf f.grade_le g.grade_le⟩

def isoWithGrade {X Y : Graded R C} (e : X.base ≅ Y.base) (h : X.grade = Y.grade) : X ≅ Y where
  hom := ⟨e.hom, le_of_eq h.symm⟩
  inv := ⟨e.inv, le_of_eq h⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

instance : MonoidalCategory (Graded R C) where
  tensorObj := tensor
  tensorUnit := ⟨𝟙_ C, ⊤⟩
  whiskerLeft X _ _ f := ⟨X.base ◁ f.hom, inf_le_inf le_rfl f.grade_le⟩
  whiskerRight f X := ⟨f.hom ▷ X.base, inf_le_inf f.grade_le le_rfl⟩
  tensorHom := tensorMap
  associator X Y Z := isoWithGrade (α_ X.base Y.base Z.base) (inf_assoc _ _ _)
  leftUnitor X := isoWithGrade (λ_ X.base) (top_inf_eq _)
  rightUnitor X := isoWithGrade (ρ_ X.base) (inf_top_eq _)
  tensorHom_def f g := Hom.ext (MonoidalCategory.tensorHom_def f.hom g.hom)
  id_tensorHom_id X Y := Hom.ext (id_tensorHom_id X.base Y.base)
  tensorHom_comp_tensorHom f g h k := Hom.ext (tensorHom_comp_tensorHom f.hom g.hom h.hom k.hom)
  whiskerLeft_id X Y := Hom.ext (whiskerLeft_id X.base Y.base)
  id_whiskerRight X Y := Hom.ext (id_whiskerRight X.base Y.base)
  associator_naturality f g h := Hom.ext (associator_naturality f.hom g.hom h.hom)
  leftUnitor_naturality f := Hom.ext (leftUnitor_naturality f.hom)
  rightUnitor_naturality f := Hom.ext (rightUnitor_naturality f.hom)
  pentagon W X Y Z := Hom.ext (pentagon W.base X.base Y.base Z.base)
  triangle X Y := Hom.ext (triangle X.base Y.base)

instance [SymmetricCategory C] : SymmetricCategory (Graded R C) where
  braiding X Y := isoWithGrade (β_ X.base Y.base) (inf_comm _ _)
  braiding_naturality_right X _ _ f :=
    Hom.ext (BraidedCategory.braiding_naturality_right X.base f.hom)
  braiding_naturality_left f Z :=
    Hom.ext (BraidedCategory.braiding_naturality_left f.hom Z.base)
  hexagon_forward X Y Z := Hom.ext (BraidedCategory.hexagon_forward X.base Y.base Z.base)
  hexagon_reverse X Y Z := Hom.ext (BraidedCategory.hexagon_reverse X.base Y.base Z.base)
  symmetry X Y := Hom.ext (SymmetricCategory.symmetry X.base Y.base)

def copy (X : Graded R C) [ComonObj X.base] : X ⟶ X ⊗ X :=
  ⟨ComonObj.comul, inf_le_left⟩

def fanout {X Y Z : Graded R C} [ComonObj X.base] (f : X ⟶ Y) (g : X ⟶ Z) : X ⟶ Y ⊗ Z :=
  copy X ≫ (f ⊗ₘ g)

end Tensor

def discardToBottom [Preorder R] [OrderBot R] (X : Graded R C) [ComonObj X.base] :
    X ⟶ (⟨𝟙_ C, ⊥⟩ : Graded R C) :=
  ⟨ComonObj.counit, bot_le⟩

end Silmaril.Formats.Graded
