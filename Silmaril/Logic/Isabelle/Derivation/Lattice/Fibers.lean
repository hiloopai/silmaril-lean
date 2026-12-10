module

public import Silmaril.Logic.Isabelle.Derivation.Institution.Thms
public import Silmaril.Logic.Institution.Syntactic.Thms
public import Silmaril.Logic.Institution.Theory.Thms

@[expose] public section

/-! # Derivability in the inclusion lattice of theory fibers -/

namespace Silmaril.Logic.Isabelle.Derivation

open CategoryTheory Institution Isabelle.Pure
open Institution.Metatheory (HolSig)

universe u

/-- Closed sets of Pure theorems as models, with membership as satisfaction. -/
noncomputable abbrev syntacticRooms : HolSig ⥤ Room.{0, 0, 0} :=
  (logic.{0} ⊥).entailmentSystem ⋙ Syntactic.toRooms

/-- The deductive closure computes exactly the theory fiber for closed-theory models. -/
theorem syntactic_fiber (A : Axioms) (S : HolSig) :
    (Theory.Fiber.ofAxioms (I := syntacticRooms) (S := S) (A.obj S)).val = (closure A).obj S :=
  Set.ext fun φ => (Syntactic.derives_iff_entails ((logic.{0} ⊥).er S) (A.obj S) φ).symm

theorem included_iff_fibers {A B : Axioms} :
    Included A B ↔ ∀ S, Theory.Fiber.ofAxioms (I := syntacticRooms) (S := S) (A.obj S) ≤
      Theory.Fiber.ofAxioms (I := syntacticRooms) (S := S) (B.obj S) := by
  rw [included_iff_generated]
  exact forall_congr' fun S => iff_of_eq (congrArg₂ (· ⊆ ·)
    (syntactic_fiber A S).symm (syntactic_fiber B S).symm)

/-- For the standard models soundness gives the forward implication. -/
theorem Included.semantic_fiber {A B : Axioms} (h : Included A B) (S : HolSig) :
    Theory.Fiber.ofAxioms (I := Pure.inst.{u}) (S := S) (A.obj S) ≤
      Theory.Fiber.ofAxioms (I := Pure.inst.{u}) (S := S) (B.obj S) :=
  (Pure.room S).theoryOf_antitone (h.models S)

end Silmaril.Logic.Isabelle.Derivation
