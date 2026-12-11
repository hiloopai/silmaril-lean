module

public import Silmaril.Logic.Institution.AxiomFamily.Labelled.Thms

@[expose] public section

/-! # Inverse model functors for an exact axiom label -/

namespace Silmaril.Logic.Institution.AxiomFamily.Labelled

open CategoryTheory

universe m n

variable {Sign : Type} [Category.{0} Sign] (I : Sign ⥤ Room.{0, m, n})
  (S : Sign) (A : AxiomFamily I)

/-- Keep the full model category at the specified label. -/
def hasLabel : ObjectProperty (Model I S) := fun M => label I M = A

def toFibre : ((institution I A).obj S).Mod ⥤ (hasLabel I S A).FullSubcategory :=
  (hasLabel I S A).lift (tag I S A) (fun _ => rfl)

def ofFibre : (hasLabel I S A).FullSubcategory ⥤ ((institution I A).obj S).Mod :=
  ObjectProperty.lift _ ((hasLabel I S A).ι ⋙ underlying I S) (fun M =>
    (model I A S M.obj.obj.2 (fun φ h => M.obj.property φ (M.property.ge S h))).property)

theorem toFibre_ofFibre : toFibre I S A ⋙ ofFibre I S A = 𝟭 _ := rfl

theorem toFibre_surjective : Function.Surjective (toFibre I S A).obj := by
  intro M
  obtain ⟨N, h⟩ := (range_tag I A M.obj).mpr M.property
  exact ⟨N, ObjectProperty.FullSubcategory.ext h⟩

theorem ofFibre_toFibre : ofFibre I S A ⋙ toFibre I S A = 𝟭 _ :=
  Functor.hext (fun M => by obtain ⟨_, rfl⟩ := toFibre_surjective I S A M; rfl) fun M N _ => by
    obtain ⟨_, rfl⟩ := toFibre_surjective I S A M
    obtain ⟨_, rfl⟩ := toFibre_surjective I S A N
    rfl

end Silmaril.Logic.Institution.AxiomFamily.Labelled
