module

public import Silmaril.Computability.Complexity.Thms

@[expose] public section

namespace Silmaril.Computability.Complexity

open Silmaril.Computability.UniformHaltingClock
open Silmaril.Computability (PolynomialClock)

example {language : Language} (p : P .binary language) : EXPTIME .binary language :=
  p_subset_exptime p

example (language : Language) :
    coNP .binary language ↔ NP .binary (fun n => ¬ language n) :=
  coNP_def .binary language

example {language : Language} (total : NP_total .binary language) :
    NP .binary language :=
  np_total_subset_np total

example {language : Language} (total : NP_total .binary language) :
    HasPolynomialCertificate .binary language ∧ HasTotalPolynomialVerifier .binary language :=
  ⟨hasPolynomialCertificate_of_np_total total, hasTotalPolynomialVerifier_of_np_total total⟩

example (language : Language) : NP_binary language ↔ HasTotalPolynomialVerifier .binary language :=
  np_iff_hasTotalPolynomialVerifier

example {language : Language} (accepting : NP .binary language) :
    ∃ cap : PolynomialClock, ∃ verified : Language,
      HasTimeDecider .polynomial .binary verified ∧
      ∀ n, language n ↔ ∃ certificate,
        InputEncoding.binary.size (Nat.pair n certificate) ≤
          cap.budget (InputEncoding.binary.size n) ∧
        verified (Nat.pair n certificate) :=
  np_has_total_certificate_checker accepting

-- The binary pair for input 1 and certificate 0 is admitted only by the larger cap.
example :
    let size := InputEncoding.binary.size (Nat.pair 1 0)
    let cap : PolynomialClock := ⟨1, by decide, 0⟩
    let larger : PolynomialClock := ⟨2, by decide, 0⟩
    cap.budget (InputEncoding.binary.size 1) < size ∧
      size ≤ larger.budget (InputEncoding.binary.size 1) := by decide

example {language : Language} (space : PSPACE .binary language) :
    PSPACE .binary (fun n => ¬ language n) :=
  pspace_complement space

end Silmaril.Computability.Complexity
