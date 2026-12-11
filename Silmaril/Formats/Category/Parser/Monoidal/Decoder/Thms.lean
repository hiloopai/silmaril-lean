module

public import Silmaril.Formats.Category.Parser.Monoidal.Decoder.Defs
import Silmaril.Proofs.Formats.Category.Parser.DecoderMonoidal

@[expose] public section

namespace Silmaril.Formats.DecoderParser
open CategoryTheory MonoidalCategory
open Silmaril.Proofs.Formats.Category.Parser.DecoderMonoidal

theorem graph_tensor_map {X Y U V : DecoderParser} (f : X ⟶ Y) (g : U ⟶ V) :
    toFunRel.map (f ⊗ₘ g) =
      (graphTensorIso X U).inv ≫ (toFunRel.map f ⊗ₘ toFunRel.map g) ≫ (graphTensorIso Y V).hom :=
  mapPair f g

def graphMonoidalData : Monoidal.InducingFunctorData toFunRel where
  μIso := graphTensorIso
  εIso := graphUnitIso
  whiskerLeft_eq := by exact mapWhiskerLeft
  whiskerRight_eq := by exact mapWhiskerRight
  tensorHom_eq f g := graph_tensor_map f g
  associator_eq _ _ _ := rfl
  leftUnitor_eq _ := rfl
  rightUnitor_eq _ := rfl

instance : MonoidalCategory DecoderParser := Monoidal.induced toFunRel graphMonoidalData

noncomputable instance : toFunRel.Monoidal := Monoidal.fromInducedMonoidal toFunRel graphMonoidalData

instance : SymmetricCategory DecoderParser where
  braiding := swap
  braiding_naturality_right := by exact swapRight
  braiding_naturality_left := by exact swapLeft
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

theorem copy_assoc (X : DecoderParser) :
    copy X ≫ (copy X ▷ X) ≫ (α_ X X X).hom = copy X ≫ (X ◁ copy X) := rfl

theorem discard_left (X : DecoderParser) : copy X ≫ (discard X ▷ X) = (λ_ X).inv := rfl

theorem discard_right (X : DecoderParser) : copy X ≫ (X ◁ discard X) = (ρ_ X).inv := rfl

theorem copy_comm (X : DecoderParser) : copy X ≫ (β_ X X).hom = copy X := rfl

theorem copy_natural {X Y : DecoderParser} (f : X ⟶ Y) :
    f ≫ copy Y = copy X ≫ (f ⊗ₘ f) := copyNatural f

theorem discard_natural_iff {X Y : DecoderParser} (f : X ⟶ Y) :
    f ≫ discard Y = discard X ↔ ∀ x, (f.transport x).isSome := discardTotal f

@[instance_reducible] def comonoid (X : DecoderParser) : ComonObj X :=
  ⟨discard X, copy X, discard_left X, discard_right X, (copy_assoc X).symm⟩

theorem commComonoid (X : DecoderParser) : letI := comonoid X; IsCommComonObj X :=
  letI := comonoid X
  ⟨copy_comm X⟩

instance : CopyDiscardCategory DecoderParser where
  comonObj := comonoid
  isCommComonObj := commComonoid
  copy_tensor _ _ := rfl
  discard_tensor _ _ := rfl
  copy_unit := rfl
  discard_unit := rfl

end Silmaril.Formats.DecoderParser
