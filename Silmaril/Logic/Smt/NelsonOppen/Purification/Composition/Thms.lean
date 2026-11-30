module

public import Silmaril.Logic.Smt.NelsonOppen.Composition.Defs
public import Silmaril.Logic.Smt.NelsonOppen.Purification.Thms
import Silmaril.Logic.Smt.NelsonOppen.Purification.Composition.Proofs

public section

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S}

/-- A mixed signed conjunction is satisfiable over the tagged theories exactly when its
purified lists are jointly satisfiable over those theories in the extended scope. -/
theorem sideSat_literals_iff_combinedSat_purify
    (T : Set (FOL.Sentence L.toFOL)) (U : Set (FOL.Sentence R.toFOL))
    (input : List (Literal (L.sum R) Γ)) :
    SideSat (L := L.sum R) (FOL.Sentence.map (L.inl R) '' T ∪ FOL.Sentence.map (L.inr R) '' U)
      Γ (input.map Literal.toFormula) ↔
    CombinedSat T U (purify input).scope (purify input).left (purify input).right :=
  Purification.CompositionProofs.sideSat_literals_iff_combinedSat_purify T U input

end Silmaril.Logic.Smt.NelsonOppen
