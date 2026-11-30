module

public import Silmaril.Logic.Smt.NelsonOppen.Search.Mixed.Defs
public import Silmaril.Logic.Smt.NelsonOppen.Search.Thms
import Silmaril.Logic.Smt.NelsonOppen.Search.Mixed.Proofs

@[expose] public section

/-! # Exact reduction from mixed FOL input to arrangement obligations -/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S}
  {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}

theorem holds_existentialClosure {Sg : FOL.Signature} {Δ : Fin k → Sg.S}
    (M : FOL.Structure Sg) (φ : FOL.Formula Sg Δ) :
    (existentialClosure φ).Holds M ↔ ∃ ρ, φ.Holds M ρ :=
  MixedProofs.holds_existentialClosure M φ

/-- Satisfaction of the encoded sentence set means satisfaction of the original mixed input. -/
theorem satisfiable_mixedSentences_iff (input : List (Literal (L.sum R) Γ)) :
    (FOL.room (L.sum R).toFOL).Satisfiable (mixedSentences T U input) ↔ MixedSat T U input :=
  MixedProofs.satisfiable_mixedSentences_iff input

/-- The room-level UNSAT judgment is equivalent to UNSAT after checked purification. -/
theorem unsatisfiable_mixedSentences_iff (input : List (Literal (L.sum R) Γ)) :
    (FOL.room (L.sum R).toFOL).Unsatisfiable (mixedSentences T U input) ↔
      ¬ CombinedSat T U (purify input).scope (purify input).left (purify input).right :=
  not_congr ((satisfiable_mixedSentences_iff input).trans
    (sideSat_literals_iff_combinedSat_purify T U input))

/-- Purification is a singleton sound reduction from the original room judgment. -/
def purificationReduction (T : Set (FOL.Sentence L.toFOL)) (U : Set (FOL.Sentence R.toFOL))
    (Γ : Fin k → S) :
    SoundReduction
      (fun p : List (Literal (L.sum R) Γ) =>
        (FOL.room (L.sum R).toFOL).Unsatisfiable (mixedSentences T U p))
      (fun q : ScopedPureProblem L R => ¬ CombinedSat T U q.scope q.problem.1 q.problem.2) :=
  SoundReduction.ofFunction purifyProblem (fun _ h => (unsatisfiable_mixedSentences_iff _).2 h)

/-- The purification step also reflects UNSAT. -/
theorem purificationReduction_complete :
    (purificationReduction T U Γ).Complete :=
  SoundReduction.complete_ofFunction _ _ fun p => (unsatisfiable_mixedSentences_iff p).1

section Search
variable [DecidableEq S]

/-- Lift the arrangement reduction across the finite scopes produced by purification. -/
def scopedArrangementReduction
    (T : Set (FOL.Sentence L.toFOL)) (U : Set (FOL.Sentence R.toFOL)) :
    SoundReduction
      (fun p : ScopedPureProblem L R => ¬ CombinedSat T U p.scope p.problem.1 p.problem.2)
      (fun q : ScopedPureProblem L R => ComponentRefuted T U q.problem) :=
  SoundReduction.ofIndexed
    (fun p (a : Arrangement p.scope) => ⟨p.size, p.scope, arrange a p.problem⟩)
    (fun p h => (arrangementReduction T U p.scope).sound p.problem (fun _ ⟨a, ha⟩ => ha ▸ h a))

/-- Cardinal availability gives the converse for arrangement reductions at every scope. -/
theorem scopedArrangementReduction_complete {C : S → Type}
    (left : CardinalAvailable C T) (right : CardinalAvailable C U) :
    (scopedArrangementReduction T U).Complete :=
  fun p h _ ⟨a, ha⟩ => ha ▸ arrangementReduction_complete left right p.problem h _ ⟨a, rfl⟩

/-- The room-level mixed refutation reduces to the component refutation of every arrangement
after checked purification. -/
def mixedArrangementReduction
    (T : Set (FOL.Sentence L.toFOL)) (U : Set (FOL.Sentence R.toFOL)) (Γ : Fin k → S) :=
  (purificationReduction T U Γ).comp (scopedArrangementReduction T U)

/-- The composed institution reduction is exact under common cardinal availability.
Use `SoundReduction.valid_iff` to express exactness as equivalence with all obligations. -/
theorem mixedArrangementReduction_complete {C : S → Type}
    (left : CardinalAvailable C T) (right : CardinalAvailable C U) :
    (mixedArrangementReduction T U Γ).Complete :=
  purificationReduction_complete.comp (scopedArrangementReduction_complete left right)

/-- Decide original mixed input by running genuine decisions on the generated component problems. -/
def decideMixedSat {C : S → Type}
    (left : CardinalAvailable C T) (right : CardinalAvailable C U)
    (input : List (Literal (L.sum R) Γ))
    (decideLeft : ∀ a : Arrangement (purify input).scope,
      Decidable (SideSat T _ (a.augment (purify input).left)))
    (decideRight : ∀ a : Arrangement (purify input).scope,
      Decidable (SideSat U _ (a.augment (purify input).right))) :
    Decidable (MixedSat T U input) :=
  letI := decideCombinedSat left right decideLeft decideRight
  decidable_of_iff _ (sideSat_literals_iff_combinedSat_purify T U input).symm

variable
  {EL : {n : Nat} → (Δ : Fin n → S) → List (FOL.Formula L.toFOL Δ) → Type}
  {ER : {n : Nat} → (Δ : Fin n → S) → List (FOL.Formula R.toFOL Δ) → Type}

/-- Run the arrangement checker on the purified problem and lift accepted refutations to
the original FOL sentence set. -/
def mixedRefutationChecker
    (left : ∀ {n : Nat} (Δ : Fin n → S), SoundChecker (fun Φ => ¬ SideSat T Δ Φ) (EL Δ))
    (right : ∀ {n : Nat} (Δ : Fin n → S), SoundChecker (fun Ψ => ¬ SideSat U Δ Ψ) (ER Δ)) :
    SoundChecker
      (fun p : List (Literal (L.sum R) Γ) =>
        (FOL.room (L.sum R).toFOL).Unsatisfiable (mixedSentences T U p))
      (fun p => RefutationEvidence (EL (purify p).scope) (ER (purify p).scope)
        (purifyProblem p).problem) where
  check p e := (refutationChecker (left _) (right _)).check (purifyProblem p).problem e
  sound {p e} h := (unsatisfiable_mixedSentences_iff p).2
    ((refutationChecker (left _) (right _)).sound (e := e) h)

/-- Return a certified institution-level UNSAT result on acceptance, or `none` on rejection. -/
def checkMixedUnsat
    (left : ∀ {n : Nat} (Δ : Fin n → S), SoundChecker (fun Φ => ¬ SideSat T Δ Φ) (EL Δ))
    (right : ∀ {n : Nat} (Δ : Fin n → S), SoundChecker (fun Ψ => ¬ SideSat U Δ Ψ) (ER Δ))
    (input : List (Literal (L.sum R) Γ))
    (e : RefutationEvidence (EL (purify input).scope) (ER (purify input).scope)
      (purifyProblem input).problem) :
    (FOL.room (L.sum R).toFOL).CertifiedResult (mixedSentences T U input) :=
  Room.checkUnsat (R := FOL.room (L.sum R).toFOL) (mixedSentences T U)
    (mixedRefutationChecker left right) input e

end Search

end Silmaril.Logic.Smt.NelsonOppen
