module

public import Silmaril.Logic.Smt.NelsonOppen.Signature

@[expose] public section

/-! # Classical satisfiability in the FOL institution -/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

/-- The sentence `∃ x : s, true`. The FOL institution itself permits empty carriers. -/
def inhabitedSentence {Sg : FOL.Signature} (s : Sg.S) : FOL.Sentence Sg :=
  ⟨fun _ => s, .not (.all (Δ := fun _ => s) rfl (.not .tt))⟩

/-- Add the classical nonemptiness requirement for the single sort as a background axiom. -/
def withInhabitedSort {Sg : FOL.Signature} (s : Sg.S) (T : Set (FOL.Sentence Sg)) :
    Set (FOL.Sentence Sg) :=
  T ∪ {inhabitedSentence s}

end Silmaril.Logic.Smt.NelsonOppen
