module

public import Silmaril.Logic.Smt.NelsonOppen.Search.Defs
public import Silmaril.Logic.Smt.NelsonOppen.StableInfinite.Defs

@[expose] public section

/-!
# Classical single-sorted Nelson–Oppen combination

Source: Greg Nelson and Derek C. Oppen, *Simplification by Cooperating Decision Procedures*
(1979), https://doi.org/10.1145/357073.357079.
-/

namespace Silmaril.Logic.Smt.NelsonOppen.Classic

open Silmaril.Logic.Institution.Examples

/-- The sentence `∃ x : s, true`, expressed with negation and universal quantification. -/
def nonemptySentence {Sg : FOL.Signature} (s : Sg.S) : FOL.Sentence Sg :=
  ⟨Fin.elim0, .not (.all (Δ := fun _ => s) (funext fun i => i.elim0) (.not .tt))⟩

/-- Add the nonempty-carrier requirement of classical first-order semantics. -/
def nonemptyTheory {Sg : FOL.Signature} (s : Sg.S) (T : Set (FOL.Sentence Sg)) :
    Set (FOL.Sentence Sg) :=
  insert (nonemptySentence s) T

variable {S : Type} {L R : Language S} {k : Nat}

/-- Classical component satisfiability with a nonempty carrier at the unique sort `s`. -/
abbrev ClassicalSideSat (s : S) (T : Set (FOL.Sentence L.toFOL)) (Γ : Fin k → S)
    (Φ : List (FOL.Formula L.toFOL Γ)) : Prop :=
  SideSat (nonemptyTheory s T) Γ Φ

/-- Classical satisfiability of the disjoint union with a nonempty shared carrier. -/
abbrev ClassicalCombinedSat (s : S) (T : Set (FOL.Sentence L.toFOL))
    (U : Set (FOL.Sentence R.toFOL)) (Γ : Fin k → S)
    (Φ : List (FOL.Formula L.toFOL Γ)) (Ψ : List (FOL.Formula R.toFOL Γ)) : Prop :=
  CombinedSat (nonemptyTheory s T) (nonemptyTheory s U) Γ Φ Ψ

end Silmaril.Logic.Smt.NelsonOppen.Classic
