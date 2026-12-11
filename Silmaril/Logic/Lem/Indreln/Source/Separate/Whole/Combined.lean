module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Whole.Inputs

/-! # Relation alternatives in a containing policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage
open Core Development Reconstruction
open Elaboration (Rules)
open Standard.Denotation.Whole (withInputLaw)

variable {f : Family} {T : TypeModel} (t : Surface.Target) (C : f.Codec T) (level : String → Nat)

/-- A backwards implication on relation jobs only. An inclusion of
one installer in a larger policy does not identify the authorizing rule. -/
def Owns (r : Rules) : Prop :=
  ∀ w s span ts rs cs p v,
    let d : Surface.Decl := ⟨span, .relations ts rs cs⟩
    (r.declaration w s d p v ∨ ∃ xs, r.declarationStep w s d p v xs) →
      (policy r.target C).declaration w s d p v ∨
      (Mapped.policy r.target level).declaration w s d p v ∨ Adapter.Justified r.target w s d p v

/-- Keep the matched installation and its model law on the same side.
The direct and mapped alternatives are those of the mapped input reader. -/
def alternatives := (withInputLaw (alignment t C) (meaning t C) pinned).union
  ((withInputLaw (Mapped.Coverage.alignment t level) (Mapped.Coverage.Inputs.meaning t level) pinned).union
    (withInputLaw Source.Coverage.alignment Source.Coverage.Inputs.meaning pinned).install).install

/-- Meaning of the selected trees. This is a disjunction on the exact
plan and trees, not a claim that every policy in a union agrees. -/
def selectedMeaning : Standard.Denotation.Whole.Meaning
    (Whole.Contract.union (contract t C)
      (Whole.Contract.union (Mapped.Coverage.contract t level) Source.Coverage.contract)) :=
  fun {_ _ e s d p} x N =>
    (∃ y : Whole.Installation (contract t C) e s d p, y.left = x ∧ meaning t C y N) ∨
    (∃ y : Whole.Installation (Mapped.Coverage.contract t level) e s d p,
      y.left.right = x ∧ Mapped.Coverage.Inputs.meaning t level y N) ∨
    (∃ y : Whole.Installation Source.Coverage.contract e s d p, y.right.right = x ∧ Source.Coverage.Inputs.meaning y N)

end Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage
