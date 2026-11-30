module

public import Silmaril.Computability.FiniteSpectrum.CertificateBounds.Defs
import Silmaril.Proofs.Computability.FiniteSpectrum.CertificateBounds.Basic

public section

namespace Silmaril.Computability.FiniteSpectrum.CertificateBounds

open Logic.FirstOrder.FiniteModelCheck

/-- Decoding succeeds precisely on the canonical word for a positive size. -/
theorem decodeSize_eq_some_iff {x : List Bool} {n : Nat} :
    decodeSize x = some n ↔ 0 < n ∧ encodeSize n = x :=
  Proofs.decodeSize_eq_some_iff

/-- A decoded size is positive and strictly less than two raised to the input length. -/
theorem decodeSize_bounds {x : List Bool} {n : Nat} (h : decodeSize x = some n) :
    0 < n ∧ n < 2 ^ x.length :=
  Proofs.decodeSize_bounds h

/-- The exact truth-table size is bounded by a polynomial in the carrier size. -/
theorem positionCount_le (σ : Signature) (n : Nat) :
    positionCount σ n ≤ σ.symbols * (n + 1) ^ maxArity σ :=
  Proofs.positionCount_le σ n

/-- For a fixed signature, the exact truth-table size is singly exponential in input length. -/
theorem positionCount_le_binary {x : List Bool} {n : Nat}
    (h : decodeSize x = some n) (σ : Signature) :
    positionCount σ n ≤ σ.symbols * 2 ^ (maxArity σ * x.length) :=
  Proofs.positionCount_le_binary h σ

/-- An accepted certificate has exactly one bit per relation and argument tuple. -/
theorem checkCertificate_length {σ : Signature} {φ : σ.language.Sentence}
    {n : Nat} {bits : List Bool} (h : checkCertificate φ n bits = true) :
    bits.length = positionCount σ n :=
  Proofs.checkCertificate_length h

/-- A binary input is in the semantic spectrum exactly when the finite model checker
accepts a truth-table certificate of at most the displayed bit length. -/
theorem mem_binarySpectrum_iff_exists_certificate {σ : Signature}
    (φ : σ.language.Sentence) (x : List Bool) :
    x ∈ binarySpectrum φ ↔
      ∃ (n : Nat) (bits : List Bool), decodeSize x = some n ∧
        bits.length ≤ σ.symbols * 2 ^ (maxArity σ * x.length) ∧
        checkCertificate φ n bits = true :=
  Proofs.mem_binarySpectrum_iff_exists_certificate φ x

/-- Exhaustive evaluation visits at most one copy of the syntax tree per assignment
at maximum quantifier depth, using `n + 1` to cover every carrier size. -/
theorem formulaVisits_le {L : FirstOrder.Language} {α : Type*} {k : Nat}
    (φ : L.BoundedFormula α k) (n : Nat) :
    formulaVisits n φ ≤ formulaNodes φ * (n + 1) ^ quantifierDepth φ :=
  Proofs.formulaVisits_le φ n

/-- The abstract operation budget for a well-formed table is singly exponential in
the length of a canonical binary input, with constants fixed by the vocabulary and sentence. -/
theorem operationBudget_le_binary {σ : Signature} (φ : σ.language.Sentence)
    {x : List Bool} {n : Nat} (h : decodeSize x = some n) :
    operationBudget φ n x.length ≤
      (1 + (σ.symbols + 1) * (2 * formulaNodes φ + 1)) *
        2 ^ ((maxArity σ + quantifierDepth φ + 1) * x.length) :=
  Proofs.operationBudget_le_binary φ h

end Silmaril.Computability.FiniteSpectrum.CertificateBounds
