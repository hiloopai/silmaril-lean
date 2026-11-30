module

public import Silmaril.Computability.FiniteSpectrum.Verifier.Defs
import Silmaril.Proofs.Computability.FiniteSpectrum.Verifier.Basic

public section

namespace Silmaril.Computability.FiniteSpectrum.Verifier

open CertificateBounds Logic.FirstOrder.FiniteModelCheck FirstOrder.Language

variable {σ : Signature}

/-- The counted verifier implements canonical decoding and the existing exact-length
finite-model certificate checker. -/
theorem verify_value (φ : σ.language.Sentence) (input certificate : List Bool) :
    (verify φ input certificate).value =
      ((decodeSize input).map fun n => checkCertificate φ n certificate).getD false :=
  Proofs.verify_value φ input certificate

/-- Acceptance requires a canonical size and an exact-length certificate whose
interpretation realizes the sentence. Those conditions also suffice. -/
theorem verify_eq_true_iff (φ : σ.language.Sentence) (input certificate : List Bool) :
    (verify φ input certificate).value = true ↔
      ∃ n, decodeSize input = some n ∧ ∃ hlen : certificate.length = positionCount σ n,
        @Sentence.Realize _ _ (tableOfBits σ n certificate hlen).toStructure φ :=
  Proofs.verify_eq_true_iff φ input certificate

/-- The verifier accepts some certificate exactly on the semantic binary spectrum. -/
theorem mem_binarySpectrum_iff (φ : σ.language.Sentence) (input : List Bool) :
    input ∈ binarySpectrum φ ↔ ∃ certificate, (verify φ input certificate).value = true :=
  Proofs.mem_binarySpectrum_iff φ input

/-- The counted execution on any certificate is bounded by a fixed multiple of the
abstract budget on a decoded input. -/
theorem verify_steps_budget (φ : σ.language.Sentence) (input certificate : List Bool)
    {n : Nat} (hn : decodeSize input = some n) :
    (verify φ input certificate).steps ≤
      (layoutWork σ + 16) * operationBudget φ n input.length :=
  Proofs.verify_steps_budget φ input certificate hn

/-- The cursor on the size word and the recorded verifier registers fit in the stated
word width, which is linear in the number of input bits at fixed signature. -/
theorem verify_word_bound (φ : σ.language.Sentence) (input certificate : List Bool) :
    max input.length (verify φ input certificate).peak < 2 ^ wordWidth σ input.length :=
  Proofs.verify_word_bound φ input certificate

/-- The instrumented word charge is singly exponential in the size input alone,
including noncanonical input and certificates of any length. -/
theorem verify_steps_binary (φ : σ.language.Sentence) (input certificate : List Bool) :
    (verify φ input certificate).steps ≤
      (layoutWork σ + 16) * (1 + (σ.symbols + 1) * (2 * formulaNodes φ + 1)) *
        2 ^ ((maxArity σ + quantifierDepth φ + 1) * input.length) :=
  Proofs.verify_steps_binary φ input certificate

end Silmaril.Computability.FiniteSpectrum.Verifier
