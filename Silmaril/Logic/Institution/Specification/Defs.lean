module

public import Silmaril.Logic.Institution.Theory

/-! Specifications are axiom presentations with semantic morphisms. Closing the
axioms and taking the existing theory institution gives their rooms and corridors. -/

@[expose] public section

namespace Silmaril.Logic.Institution.Spec

open CategoryTheory

universe u v w m₁ m₂

variable {Sign : Type u} [Category.{v} Sign] (I : Sign ⥤ Room.{w, m₁, m₂})

/-- Regard presentations and their syntactic morphisms as specifications. -/
def ofPresentation : Presentation I ⥤ Spec I where
  obj P := ⟨P.sig, P.axioms⟩
  map f := ofPresentationHom f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The institution over axiom presentations with semantic specification morphisms.
Sentences and their translations are inherited from `I`. Models form the full
subcategory satisfying the axioms, which has the same objects as the restriction
to their semantic closure by `Room.modelsOf_closure`. -/
def institution : Spec I ⥤ Room.{w, m₁, m₂} := closure I ⋙ Theory.institution I

/-- Compare each specification's room with its ambient signature's room. Sentence
translation is the identity, and model reduct includes the full subcategory. -/
def restrict : forget I ⋙ I ⟶ institution I where
  app P := ⟨id, ObjectProperty.ι (Theory.modelsProperty ((closure I).obj P).sentences),
    fun _ _ => Iff.rfl⟩
  naturality _ _ _ := Room.hom_ext rfl rfl

end Silmaril.Logic.Institution.Spec
