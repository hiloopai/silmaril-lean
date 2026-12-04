module

public import Silmaril.Formats.Category.Parser.Monoidal.Defs
public import Mathlib.CategoryTheory.CopyDiscardCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory
import Silmaril.Proofs.Formats.Category.Parser.Monoidal

/-! Products retain both parser observations. The input side stays partial, so the
tensor unit need not be terminal. -/

@[expose] public section

namespace Silmaril.Formats
open CategoryTheory MonoidalCategory
open Silmaril.Proofs.Formats.Category.Parser.Monoidal

namespace RelParser

instance : MonoidalCategory RelParser where
  tensorHom_def := by exact relPair_def
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom := by exact relPair_comp
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality := by exact relAssoc
  leftUnitor_naturality := by exact relLeft
  rightUnitor_naturality := by exact relRight
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : SymmetricCategory RelParser where
  braiding := swap
  braiding_naturality_right := by exact swapRight
  braiding_naturality_left := by exact swapLeft
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

theorem copy_assoc (X : RelParser) :
    copy X ≫ (copy X ▷ X) ≫ (α_ X X X).hom = copy X ≫ (X ◁ copy X) := rfl

theorem discard_left (X : RelParser) : copy X ≫ (discard X ▷ X) = (λ_ X).inv := rfl

theorem discard_right (X : RelParser) : copy X ≫ (X ◁ discard X) = (ρ_ X).inv := rfl

theorem copy_comm (X : RelParser) : copy X ≫ (β_ X X).hom = copy X := rfl

theorem copy_natural {X Y : RelParser} (f : X ⟶ Y) :
    f ≫ copy Y = copy X ≫ (f ⊗ₘ f) := copyNatural f

/-- Deletion is natural precisely for total transports. Partial input transport
explains the lack of a terminal parser in the ambient category. -/
theorem discard_natural_iff {X Y : RelParser} (f : X ⟶ Y) :
    f ≫ discard Y = discard X ↔ ∀ x, (f.transport x).isSome := discardTotal f

@[instance_reducible] def comonoid (X : RelParser) : ComonObj X :=
  ⟨discard X, copy X, discard_left X, discard_right X, (copy_assoc X).symm⟩

theorem commComonoid (X : RelParser) : letI := comonoid X; IsCommComonObj X :=
  letI := comonoid X
  ⟨copy_comm X⟩

instance : CopyDiscardCategory RelParser where
  comonObj := comonoid
  isCommComonObj := commComonoid
  copy_tensor _ _ := rfl
  discard_tensor _ _ := rfl
  copy_unit := rfl
  discard_unit := rfl

instance : RelParser.IsFunctional.IsMonoidal where
  prop_unit := by intro _ a b _ _; cases a; cases b; rfl
  prop_tensor _ _ hx hy := fun _ _ _ h k => Prod.ext (hx h.1 k.1) (hy h.2 k.2)

end RelParser

namespace FunRelParser

abbrev toRel : FunRelParser ⥤ RelParser := forget

instance : SymmetricCategory FunRelParser where
  braiding X Y := RelParser.IsFunctional.isoMk (β_ X.obj Y.obj)
  braiding_naturality_right X _ _ f :=
    toRel.map_injective (BraidedCategory.braiding_naturality_right X.obj f.hom)
  braiding_naturality_left f Z :=
    toRel.map_injective (BraidedCategory.braiding_naturality_left f.hom Z.obj)
  hexagon_forward X Y Z :=
    toRel.map_injective (BraidedCategory.hexagon_forward X.obj Y.obj Z.obj)
  hexagon_reverse X Y Z :=
    toRel.map_injective (BraidedCategory.hexagon_reverse X.obj Y.obj Z.obj)
  symmetry X Y := toRel.map_injective (SymmetricCategory.symmetry X.obj Y.obj)

def copy (X : FunRelParser) : X ⟶ X ⊗ X := ⟨RelParser.copy X.obj⟩

def discard (X : FunRelParser) : X ⟶ 𝟙_ FunRelParser := ⟨RelParser.discard X.obj⟩

def fanout {X Y Z : FunRelParser} (f : X ⟶ Y) (g : X ⟶ Z) : X ⟶ Y ⊗ Z :=
  copy X ≫ (f ⊗ₘ g)

theorem copy_assoc (X : FunRelParser) :
    copy X ≫ (copy X ▷ X) ≫ (α_ X X X).hom = copy X ≫ (X ◁ copy X) :=
  toRel.map_injective (RelParser.copy_assoc X.obj)

theorem discard_left (X : FunRelParser) : copy X ≫ (discard X ▷ X) = (λ_ X).inv :=
  toRel.map_injective (RelParser.discard_left X.obj)

theorem discard_right (X : FunRelParser) : copy X ≫ (X ◁ discard X) = (ρ_ X).inv :=
  toRel.map_injective (RelParser.discard_right X.obj)

theorem copy_comm (X : FunRelParser) : copy X ≫ (β_ X X).hom = copy X :=
  toRel.map_injective (RelParser.copy_comm X.obj)

theorem copy_natural {X Y : FunRelParser} (f : X ⟶ Y) :
    f ≫ copy Y = copy X ≫ (f ⊗ₘ f) := toRel.map_injective (RelParser.copy_natural f.hom)

theorem discard_natural_iff {X Y : FunRelParser} (f : X ⟶ Y) :
    f ≫ discard Y = discard X ↔ ∀ x, (f.hom.transport x).isSome :=
  toRel.map_injective.eq_iff.symm.trans (RelParser.discard_natural_iff f.hom)

@[instance_reducible] def comonoid (X : FunRelParser) : ComonObj X :=
  ⟨discard X, copy X, discard_left X, discard_right X, (copy_assoc X).symm⟩

theorem commComonoid (X : FunRelParser) : letI := comonoid X; IsCommComonObj X :=
  letI := comonoid X
  ⟨copy_comm X⟩

instance : CopyDiscardCategory FunRelParser where
  comonObj := comonoid
  isCommComonObj := commComonoid
  copy_tensor _ _ := rfl
  discard_tensor _ _ := rfl
  copy_unit := rfl
  discard_unit := rfl

end FunRelParser
end Silmaril.Formats
