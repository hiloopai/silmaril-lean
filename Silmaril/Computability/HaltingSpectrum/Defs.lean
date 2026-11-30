module

public import Mathlib.Computability.RE

/-! # Halting spectra of natural-number inputs -/

@[expose] public section

namespace Silmaril.Computability.HaltingSpectrum

open Nat.Partrec (Code)

/-- The input set recognized by a single program in a model with Nat inputs. -/
def ModelSpectrum {Program : Type*} (halts : Program → Nat → Prop) (s : Set Nat) : Prop :=
  ∃ p, {n | halts p n} = s

/-- The inputs on which a Mathlib code terminates, regardless of its return value. -/
def spectrum (c : Code) : Set Nat :=
  {n | (c.eval n).Dom}

/-- A single fixed code recognizes the set by halting. -/
def IsSpectrum (s : Set Nat) : Prop :=
  ∃ c : Code, spectrum c = s

/-- The indices whose generated code terminates on the common blank input `0`. -/
def blankSpectrum (family : Nat → Code) : Set Nat :=
  {n | ((family n).eval 0).Dom}

/-- A total computable generator recognizes the set by running each code on blank input. -/
def IsBlankSpectrum (s : Set Nat) : Prop :=
  ∃ family : Nat → Code, Computable family ∧ blankSpectrum family = s

/-- Specialize a code at an input using s-m-n, making the new code ignore its argument. -/
def specialize (c : Code) (n : Nat) : Code :=
  (Code.comp c Code.left).curry n

end Silmaril.Computability.HaltingSpectrum
