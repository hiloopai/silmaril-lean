module

public import Mathlib.Computability.RE
public import Silmaril.Logic.FirstOrder.FiniteModelCheck.Defs
public import Silmaril.Logic.FiniteSpectrum.Thms
import Silmaril.Proofs.Logic.FirstOrder.FiniteModelCheck.Correctness
import Silmaril.Proofs.Logic.FirstOrder.FiniteModelCheck.Computability

public section

namespace Silmaril.Logic.FirstOrder.FiniteModelCheck

open FirstOrder.Language

variable {σ : Signature} {n : Nat}

/-- Every Boolean interpretation appears in the exhaustive enumeration. -/
theorem mem_interpretations (table : Interpretation σ n) : table ∈ interpretations σ n :=
  Proofs.Logic.FirstOrder.FiniteModelCheck.mem_interpretations table

/-- Boolean model checking agrees with Mathlib's satisfaction of bounded formulas. -/
theorem eval_eq_true_iff {α : Type*} (table : Interpretation σ n) (v : α → Fin n)
    {k : Nat} (φ : σ.language.BoundedFormula α k) (xs : Fin k → Fin n) :
    eval table v φ xs = true ↔ @BoundedFormula.Realize _ _ table.toStructure _ _ φ v xs :=
  Proofs.Logic.FirstOrder.FiniteModelCheck.eval_eq_true_iff table v φ xs

/-- Boolean model checking agrees with Mathlib's satisfaction of sentences. -/
theorem evalSentence_eq_true_iff (table : Interpretation σ n) (φ : σ.language.Sentence) :
    evalSentence table φ = true ↔ @Sentence.Realize _ _ table.toStructure φ :=
  Proofs.Logic.FirstOrder.FiniteModelCheck.evalSentence_eq_true_iff table φ

/-- The search succeeds exactly when the size is positive and some Mathlib structure on
the standard carrier realizes the sentence. -/
theorem spectrumDecide_eq_true_iff_fin (φ : σ.language.Sentence) (n : Nat) :
    spectrumDecide φ n = true ↔
      0 < n ∧ ∃ S : σ.language.Structure (Fin n), @Sentence.Realize _ _ S φ :=
  Proofs.Logic.FirstOrder.FiniteModelCheck.spectrumDecide_eq_true_iff_fin φ n

/-- The executable search decides membership in the positive-size first-order spectrum. -/
theorem spectrumDecide_eq_true_iff (φ : σ.language.Sentence) (n : Nat) :
    spectrumDecide φ n = true ↔ n ∈ FiniteSpectrum.spectrum φ :=
  spectrumDecide_eq_true_iff_fin φ n

/-- For every fixed signature and sentence, the same executable function is primitive recursive
in the numerical carrier size. -/
theorem spectrumDecide_primrec (φ : σ.language.Sentence) : Primrec (spectrumDecide φ) :=
  Proofs.Logic.FirstOrder.FiniteModelCheck.spectrumDecide_primrec φ

/-- Membership in the positive-size spectrum of a fixed relational sentence is primitive
recursive. -/
theorem spectrum_primrecPred (φ : σ.language.Sentence) :
    PrimrecPred (fun n => n ∈ FiniteSpectrum.spectrum φ) :=
  PrimrecPred.of_eq
    ⟨fun _ => inferInstance, (spectrumDecide_primrec φ).of_eq fun n => by simp⟩
    (spectrumDecide_eq_true_iff φ)

/-- Membership in the positive-size spectrum of a fixed relational sentence is computable. -/
theorem spectrum_computablePred (φ : σ.language.Sentence) :
    ComputablePred (fun n => n ∈ FiniteSpectrum.spectrum φ) :=
  (spectrum_primrecPred φ).computablePred

end Silmaril.Logic.FirstOrder.FiniteModelCheck
