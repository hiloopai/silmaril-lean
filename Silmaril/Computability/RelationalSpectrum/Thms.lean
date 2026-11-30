module

public import Silmaril.Computability.HaltingSpectrum.Thms
public import Silmaril.Logic.FiniteSpectrum.Thms
public import Silmaril.Logic.FirstOrder.FiniteModelCheck.Thms

/-!
# From finite relational models to halting spectra

The signatures are finite lists of relation symbols with fixed arities, including
arity zero. The language has logical equality. For each fixed signature and
sentence, the input to the computation is the proposed carrier size.
-/

public section

namespace Silmaril.Computability.RelationalSpectrum

open Silmaril.Logic.FirstOrder.FiniteModelCheck (Signature spectrum_primrecPred)

variable {σ : Signature}

/-- Membership in the positive-size first-order spectrum is computable. -/
theorem computablePred_spectrum (φ : σ.language.Sentence) :
    ComputablePred (· ∈ Silmaril.Logic.FiniteSpectrum.spectrum φ) :=
  (spectrum_primrecPred φ).computablePred

/-- Two fixed programs recognize the first-order spectrum and its complement in `Nat`,
respectively, by halting on the input size. In particular, the second program halts on zero. -/
theorem haltingSpectra_spectrum (φ : σ.language.Sentence) :
    HaltingSpectrum.IsSpectrum (Silmaril.Logic.FiniteSpectrum.spectrum φ) ∧
      HaltingSpectrum.IsSpectrum (Silmaril.Logic.FiniteSpectrum.spectrum φ)ᶜ :=
  (HaltingSpectrum.computablePred_iff_spectra _).mp (computablePred_spectrum φ)

end Silmaril.Computability.RelationalSpectrum
