module

public import Silmaril.Logic.Reduction.Thms
public import Silmaril.Logic.Smt.NelsonOppen.Search.Refutation.Defs
import Silmaril.Logic.Smt.NelsonOppen.Search.Refutation.Proofs

@[expose] public section

/-! # Checked refutations by exhaustive arrangement search -/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S} [DecidableEq S]
  {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}

/-- A combined refutation follows if each arrangement has an unsatisfiable component. -/
def arrangementReduction (T : Set (FOL.Sentence L.toFOL)) (U : Set (FOL.Sentence R.toFOL))
    (Γ : Fin k → S) :
    SoundReduction (fun p : PureProblem L R Γ => ¬ CombinedSat T U Γ p.1 p.2)
      (ComponentRefuted T U (Γ := Γ)) :=
  SoundReduction.ofIndexed (fun p (a : Arrangement Γ) => arrange a p)
    (fun _ => by exact RefutationProofs.not_combinedSat_of_refuted_arrangements)

/-- The arrangement reduction is exact under common cardinal availability. -/
theorem arrangementReduction_complete {C : S → Type}
    (left : CardinalAvailable C T) (right : CardinalAvailable C U) :
    (arrangementReduction T U Γ).Complete :=
  fun _ h _ ⟨a, ha⟩ => ha ▸ RefutationProofs.refuted_arrangements_of_not_combinedSat left right h a

/-- Accept only when a sound local checker accepts evidence for every enumerated arrangement.
The checker needs no cardinal-availability or local completeness hypotheses. -/
def refutationChecker
    {EL : List (FOL.Formula L.toFOL Γ) → Type}
    {ER : List (FOL.Formula R.toFOL Γ) → Type}
    (left : SoundChecker (fun Φ => ¬ SideSat T Γ Φ) EL)
    (right : SoundChecker (fun Ψ => ¬ SideSat U Γ Ψ) ER) :
    SoundChecker (fun p : PureProblem L R Γ => ¬ CombinedSat T U Γ p.1 p.2)
      (RefutationEvidence EL ER) where
  check p e :=
    decide (∀ a ∈ Arrangement.enumerate Γ, checkComponent left right (arrange a p) (e a) = true)
  sound h := by
    exact RefutationProofs.not_combinedSat_of_refuted_arrangements fun a =>
      RefutationProofs.checkComponent_sound left right
        (of_decide_eq_true h a (Arrangement.mem_enumerate a))

end Silmaril.Logic.Smt.NelsonOppen
