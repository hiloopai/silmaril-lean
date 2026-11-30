module

public import Silmaril.Logic.Institution.Specification.Defs
public import Silmaril.Logic.Inst.Satisfiability.Defs
import Silmaril.Proofs.Logic.Institution.Specification.Models

@[expose] public section

namespace Silmaril.Logic.Institution.Spec

open CategoryTheory

universe u v w m₁ m₂

variable {Sign : Type u} [Category.{v} Sign] {I : Sign ⥤ Room.{w, m₁, m₂}}

/-- Forgetting the restriction gives exactly the ambient models of the axioms
and the local premises. -/
theorem image_modelsOf (P : Spec I) (Γ : Set (I.obj P.sig).Sen) :
    ((restrict I).app P).mod.obj '' (((institution I).obj P).modelsOf Γ) =
      (I.obj P.sig).modelsOf (P.axioms ∪ Γ) :=
  Proofs.Logic.Institution.Specification.image_modelsOf P Γ

/-- Entailment in a specification's room is ambient entailment from its axioms
and the local premises. -/
theorem entails_iff (P : Spec I) (Γ : Set (I.obj P.sig).Sen) (φ : (I.obj P.sig).Sen) :
    ((institution I).obj P).Entails Γ φ ↔ (I.obj P.sig).Entails (P.axioms ∪ Γ) φ :=
  Proofs.Logic.Institution.Specification.entails_iff P Γ φ

/-- A model of the local premises in the specification's room is a model of both
its axioms and the local premises in the ambient room, and conversely. -/
theorem satisfiable_iff (P : Spec I) (Γ : Set (I.obj P.sig).Sen) :
    ((institution I).obj P).Satisfiable Γ ↔ (I.obj P.sig).Satisfiable (P.axioms ∪ Γ) := by
  change (((institution I).obj P).modelsOf Γ).Nonempty ↔ ((I.obj P.sig).modelsOf (P.axioms ∪ Γ)).Nonempty
  rw [← image_modelsOf P Γ]
  exact Set.image_nonempty.symm

/-- Refutations in the specification's room are exactly refutations of the
axioms together with the local premises in the ambient room. -/
theorem unsatisfiable_iff (P : Spec I) (Γ : Set (I.obj P.sig).Sen) :
    ((institution I).obj P).Unsatisfiable Γ ↔ (I.obj P.sig).Unsatisfiable (P.axioms ∪ Γ) :=
  not_congr (satisfiable_iff P Γ)

end Silmaril.Logic.Institution.Spec
