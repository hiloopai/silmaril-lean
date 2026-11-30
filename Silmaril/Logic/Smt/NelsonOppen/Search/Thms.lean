module

public import Silmaril.Logic.Smt.NelsonOppen.Search.Defs
public import Silmaril.Logic.Smt.NelsonOppen.Composition.Thms
import Silmaril.Logic.Smt.NelsonOppen.Search.Proofs

@[expose] public section

/-! # Nelson–Oppen composition via finite arrangements -/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S}
  {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}
  {Φ : List (FOL.Formula L.toFOL Γ)} {Ψ : List (FOL.Formula R.toFOL Γ)}
  [DecidableEq S]

/-- A combined model yields a single enumerated arrangement and two component witnesses. -/
theorem exists_arrangement_of_combinedSat (h : CombinedSat T U Γ Φ Ψ) :
    ∃ a ∈ Arrangement.enumerate Γ, SideSat T Γ (a.augment Φ) ∧
      SideSat U Γ (a.augment Ψ) :=
  SearchProofs.exists_arrangement_of_combinedSat h

/-- Two witnesses for the same arrangement on prescribed carriers can be combined. -/
theorem combinedSat_of_satOn_arrangement {C : S → Type} (a : Arrangement Γ)
    (left : SatOn C T Γ (a.augment Φ)) (right : SatOn C U Γ (a.augment Ψ)) :
    CombinedSat T U Γ Φ Ψ :=
  SearchProofs.combinedSat_of_satOn_arrangement a left right

/-- If both theories offer models on the same prescribed carriers for satisfiable formula
lists, combined satisfiability is exactly success on some enumerated arrangement. -/
theorem combinedSat_iff_arrangements {C : S → Type}
    (left : CardinalAvailable C T) (right : CardinalAvailable C U) :
    CombinedSat T U Γ Φ Ψ ↔
      ∃ a ∈ Arrangement.enumerate Γ, SideSat T Γ (a.augment Φ) ∧
        SideSat U Γ (a.augment Ψ) :=
  ⟨exists_arrangement_of_combinedSat, fun ⟨a, _, hL, hR⟩ =>
    combinedSat_of_satOn_arrangement a (left Γ _ hL) (right Γ _ hR)⟩

/-- Exhaustive finite search gives a decision when the two component tests are decisions
and both theories have the stipulated common sortwise cardinalities available. -/
def decideCombinedSat {C : S → Type}
    (left : CardinalAvailable C T) (right : CardinalAvailable C U)
    (decideLeft : ∀ a : Arrangement Γ, Decidable (SideSat T Γ (a.augment Φ)))
    (decideRight : ∀ a : Arrangement Γ, Decidable (SideSat U Γ (a.augment Ψ))) :
    Decidable (CombinedSat T U Γ Φ Ψ) :=
  letI (a : Arrangement Γ) := decideLeft a
  letI (a : Arrangement Γ) := decideRight a
  decidable_of_iff _ (combinedSat_iff_arrangements left right).symm

end Silmaril.Logic.Smt.NelsonOppen
