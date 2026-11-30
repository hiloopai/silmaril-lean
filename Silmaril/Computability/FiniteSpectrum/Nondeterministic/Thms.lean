module

public import Silmaril.Computability.FiniteSpectrum.Nondeterministic.Defs
import Silmaril.Proofs.Computability.FiniteSpectrum.Nondeterministic.Basic

public section

namespace Silmaril.Computability.FiniteSpectrum.Nondeterministic

open CertificateBounds Logic.FirstOrder.FiniteModelCheck
open Verifier (Run)

variable {σ : Signature} {φ : σ.language.Sentence} {input : List Bool}

/-- Preparation rejects malformed input and returns the exact table size on canonical input. -/
theorem prepare_value (σ : Signature) (input : List Bool) :
    (prepare σ input).value = (decodeSize input).map (positionCount σ) :=
  Proofs.prepare_value σ input

/-- Each write consumes one unit of the remaining count and adds one bit. Every bit sequence
of the corresponding length occurs on some path. -/
theorem guessPath_iff {count : Nat} {first last : GuessState} :
    GuessPath count first last ↔
      first.remaining = count + last.remaining ∧
        ∃ bits : List Bool, bits.length = count ∧ last.suffix = bits ++ first.suffix :=
  Proofs.guessPath_iff

/-- No prefix can run more writes than the initial count, and every prefix can be extended
to a completed guess by taking exactly the remaining number of write transitions. -/
theorem guessPath_can_finish {count : Nat} {first last : GuessState}
    (path : GuessPath count first last) :
    ∃ certificate, GuessPath last.remaining last ⟨0, certificate⟩ ∧
      count + last.remaining = first.remaining :=
  Proofs.guessPath_can_finish path

/-- Each possible exact-length certificate has a branch with its verifier result. -/
theorem branch_of_certificate {n : Nat} (hn : decodeSize input = some n)
    {certificate : List Bool} (hlen : certificate.length = positionCount σ n) :
    ∃ run, Branch φ input run ∧ run.value = (Verifier.verify φ input certificate).value :=
  Proofs.branch_of_certificate hn hlen

/-- Every input has a complete branch, including the zero-length table and malformed input. -/
theorem branch_total (φ : σ.language.Sentence) (input : List Bool) :
    ∃ run, Branch φ input run := Proofs.branch_total φ input

/-- Malformed size words reject before any guesses are made. -/
theorem branch_malformed {run : Run Bool} (hn : decodeSize input = none)
    (h : Branch φ input run) : run.value = false :=
  Proofs.branch_malformed hn h

/-- The word program recognizes the canonical binary finite-model spectrum. -/
theorem accepts_iff (φ : σ.language.Sentence) (input : List Bool) :
    Accepts φ input ↔ input ∈ binarySpectrum φ := Proofs.accepts_iff φ input

/-- The input cursor, all write cursors, and the counted deterministic registers fit in
the verifier's linear word width on every branch. -/
theorem branch_word_bound {run : Run Bool} (h : Branch φ input run) :
    max input.length run.peak < 2 ^ Verifier.wordWidth σ input.length :=
  Proofs.branch_word_bound h

/-- Every branch fits the same singly exponential word-instruction budget. -/
theorem branch_time_bound {run : Run Bool} (h : Branch φ input run) :
    run.steps ≤ timeBound φ input.length := Proofs.branch_time_bound h

end Silmaril.Computability.FiniteSpectrum.Nondeterministic
