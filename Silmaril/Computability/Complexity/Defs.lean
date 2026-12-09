module

public import Silmaril.Computability.CappedSpace.Defs
public import Silmaril.Computability.UniformHaltingClock.Defs

/-! # Resource-bounded language classes

The classes in this module are tied to the finite TM2 programs and the
inclusive transition costs exposed by `UniformHaltingClock`.  A certificate is
an explicitly encoded natural-number witness.  PSPACE uses the deterministic
configuration model from `CappedSpace`, together with a finite configuration
bound for each input cap.
-/

@[expose] public section

namespace Silmaril.Computability.Complexity

open Silmaril.Computability
open Silmaril.Computability.UniformHaltingClock

abbrev Language := Nat → Prop

def P (encoding : InputEncoding) (language : Language) : Prop :=
  HasTimeDecider .polynomial encoding language

def P_binary (language : Language) : Prop := P .binary language

def EXPTIME (encoding : InputEncoding) (language : Language) : Prop :=
  HasTimeDecider .exponential encoding language

def EXPTIME_binary (language : Language) : Prop := EXPTIME .binary language

/-- The original accepting verifier formulation with one clock for both pair
length and runtime. -/
def HasPolynomialCertificate (encoding : InputEncoding) (language : Language) : Prop :=
  ∃ verifier : Program, ∃ clock : PolynomialClock, ∀ n,
    language n ↔ ∃ certificate,
      encoding.size (Nat.pair n certificate) ≤ clock.budget (encoding.size n) ∧
      ∃ steps, verifier.Returns encoding (Nat.pair n certificate) true steps ∧
        steps ≤ clock.budget (encoding.size (Nat.pair n certificate))

/-- The original total verifier formulation with one clock for both pair
length and runtime. -/
def HasPolynomialCertificateDecider (encoding : InputEncoding) (language : Language) : Prop :=
  ∃ verifier : Program, ∃ clock : PolynomialClock, ∃ verified : Language,
    (∀ m, ∃ result steps,
      verifier.Returns encoding m result steps ∧
      steps ≤ clock.budget (encoding.size m) ∧
      (result = true ↔ verified m)) ∧
    ∀ n, language n ↔ ∃ certificate,
      encoding.size (Nat.pair n certificate) ≤ clock.budget (encoding.size n) ∧
      verified (Nat.pair n certificate)

/-- The cap bounds the encoded pair length as a function of the original
input length. The runtime clock bounds transitions to an accepting halt as a
function of the encoded pair length. -/
def NP (encoding : InputEncoding) (language : Language) : Prop :=
  ∃ verifier : Program, ∃ cap runtime : PolynomialClock, ∀ n,
    language n ↔ ∃ certificate,
      encoding.size (Nat.pair n certificate) ≤ cap.budget (encoding.size n) ∧
      ∃ steps, verifier.Returns encoding (Nat.pair n certificate) true steps ∧
        steps ≤ runtime.budget (encoding.size (Nat.pair n certificate))

/-- A total TM2 verifier with its own polynomial runtime clock, quantified in
`HasTimeDecider`. The cap on encoded pair length is independent. -/
def HasTotalPolynomialVerifier (encoding : InputEncoding) (language : Language) : Prop :=
  ∃ cap : PolynomialClock, ∃ verified : Language,
    HasTimeDecider .polynomial encoding verified ∧
    ∀ n, language n ↔ ∃ certificate,
      encoding.size (Nat.pair n certificate) ≤ cap.budget (encoding.size n) ∧
      verified (Nat.pair n certificate)

/-- Compatibility name for the original total verifier with one clock. -/
def NP_total (encoding : InputEncoding) (language : Language) : Prop :=
  HasPolynomialCertificateDecider encoding language

def NP_binary (language : Language) : Prop := NP .binary language

def coNP (encoding : InputEncoding) (language : Language) : Prop :=
  NP encoding (fun n => ¬ language n)

def coNP_binary (language : Language) : Prop := coNP .binary language

open Silmaril.Computability.CappedSpace

/-! A PSPACE witness supplies the finite machine, its polynomial cap, and a
finite bound on the cap-respecting configurations.  `correct` is an exact
Boolean decision equation, so timeout behavior cannot be mistaken for a
rejection. -/
structure SpaceDecider (encoding : InputEncoding) (language : Language) where
  Config : Type
  machine : Machine Config
  initial : Nat → Config
  clock : PolynomialClock
  count : Nat → Nat
  capBound : ∀ n, machine.CapBound (clock.budget (encoding.size n)) (count n)
  total : ∀ n, ∃ length final,
    machine.RespectsCap (clock.budget (encoding.size n)) length (initial n) final ∧
      machine.step final = none
  correct : ∀ n length final,
    machine.RespectsCap (clock.budget (encoding.size n)) length (initial n) final →
      machine.step final = none →
      (machine.accept final = true ↔ language n)

def PSPACE (encoding : InputEncoding) (language : Language) : Prop :=
  Nonempty (SpaceDecider encoding language)

def PSPACE_binary (language : Language) : Prop := PSPACE .binary language

end Silmaril.Computability.Complexity
