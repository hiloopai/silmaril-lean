module

public import Silmaril.Logic.Smt.NelsonOppen.Composition.Defs
import Silmaril.Logic.Smt.NelsonOppen.Composition.Proofs

@[expose] public section

/-! # Nelson–Oppen model composition -/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S}
  {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}
  {Φ : List (FOL.Formula L.toFOL Γ)} {Ψ : List (FOL.Formula R.toFOL Γ)}

/-- The two reducts of a combined model share their carriers and assignment. -/
theorem equicardinalSat_of_combinedSat (h : CombinedSat T U Γ Φ Ψ) :
    EquicardinalSat T U Γ Φ Ψ :=
  CompositionProofs.equicardinalSat_of_combinedSat h

/-- Align the finite assignments on all sorts and glue the tagged interpretations. -/
theorem combinedSat_of_equicardinalSat (h : EquicardinalSat T U Γ Φ Ψ) :
    CombinedSat T U Γ Φ Ψ :=
  CompositionProofs.combinedSat_of_equicardinalSat h

/-- Satisfiability of pure formula lists in the disjoint sum is equivalent to satisfiability
in two sortwise equicardinal models with the same assignment equality pattern. -/
theorem combinedSat_iff_equicardinalSat :
    CombinedSat T U Γ Φ Ψ ↔ EquicardinalSat T U Γ Φ Ψ :=
  ⟨equicardinalSat_of_combinedSat, combinedSat_of_equicardinalSat⟩

end Silmaril.Logic.Smt.NelsonOppen
