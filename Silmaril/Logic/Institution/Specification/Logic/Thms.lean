module

public import Silmaril.Logic.Institution.Specification.Logic.Defs
public import Silmaril.Logic.Institution.Specification.Thms
public import Silmaril.Logic.Institution.Solving.Defs

@[expose] public section

namespace Silmaril.Logic.Institution.Metatheory.LogicalSystem

open CategoryTheory

universe u v w m₁ m₂

variable {Sign : Type u} [Category.{v} Sign] {L : LogicalSystem.{u, v, w, m₁, m₂} Sign}

/-- Derivability in the lifted institution is derivability over the presentation
in the original logical system. -/
theorem onPresentations_derives_iff (P : Presentation L.I) (Γ : Set (L.I.obj P.sig).Sen)
    (φ : (L.I.obj P.sig).Sen) : L.onPresentations.Derives P Γ φ ↔ L.DerivesOver P Γ φ :=
  Iff.rfl

/-- A sound base logic stays sound when presentations supply its premises and
restrict its models. -/
theorem onPresentations_sound (sound : L.Sound) : L.onPresentations.Sound := by
  intro P Γ φ d
  exact (Spec.entails_iff ((Spec.ofPresentation L.I).obj P) Γ φ).mpr (sound P.sig _ _ d)

end Silmaril.Logic.Institution.Metatheory.LogicalSystem
