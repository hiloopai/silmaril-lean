module

public import Silmaril.Logic.Institution.Specification.Defs
public import Silmaril.Logic.Consequence.Theory.Defs

/-! A chosen calculus can use the axioms of a presentation as extra premises.
Syntactic presentation morphisms carry axioms into axioms and hence transport
these derivations. Transport across a semantic specification morphism requires
derivability of the translated axioms in the target calculus. -/

@[expose] public section

namespace Silmaril.Logic.Institution.Metatheory.LogicalSystem

open CategoryTheory

universe u v w m₁ m₂

variable {Sign : Type u} [Category.{v} Sign]

/-- Lift a logical system to presentations with syntactic morphisms. Its room is
the specification room, and its derivations may use the presentation's axioms. -/
def onPresentations (L : LogicalSystem.{u, v, w, m₁, m₂} Sign) :
    LogicalSystem.{max u w, v, w, m₁, m₂} (Presentation L.I) where
  I := Spec.ofPresentation L.I ⋙ Spec.institution L.I
  Derives P := (Consequence.ER.withTheory (L.er P.sig) P.axioms).Derives
  refl P := (Consequence.ER.withTheory (L.er P.sig) P.axioms).refl
  mono P := (Consequence.ER.withTheory (L.er P.sig) P.axioms).mono
  trans P := (Consequence.ER.withTheory (L.er P.sig) P.axioms).trans
  map_derives {P Q} f {Γ _} d := L.mono Q.sig
    ((Set.image_union (L.I.map f.sig).sen P.axioms Γ).subset.trans
      (Set.union_subset_union (Set.image_subset_iff.mpr f.mapsTo) Set.Subset.rfl))
    (L.map_derives f.sig d)

end Silmaril.Logic.Institution.Metatheory.LogicalSystem
