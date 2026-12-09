module

public import Silmaril.Languages.Starlark.IntegerText.Defs

public section

namespace Silmaril.Languages.Starlark.IntegerText

/-- Positional notation: the head digit has weight `base ^ tail.length`.
This interpretation does not use the executable Horner accumulator. -/
inductive DigitsValue (base : Nat) : List Char → Nat → Prop where
  | nil : DigitsValue base [] 0
  | cons {c : Char} {rest : List Char} {n : Nat} : digitCode c < base → DigitsValue base rest n →
      DigitsValue base (c :: rest) (digitCode c * base ^ rest.length + n)

abbrev NonemptyDigits (base : Nat) (text : List Char) (n : Nat) : Prop :=
  text ≠ [] ∧ DigitsValue base text n

inductive MagnitudeValue (base : Nat) (text : List Char) : Nat → Prop where
  | prefixed {n : Nat} : takesPrefix base text → NonemptyDigits (detectedBase text) (text.drop 2) n →
      MagnitudeValue base text n
  | zeros : ¬takesPrefix base text → autoZeros base text → (∀ c ∈ text, c = '0') → MagnitudeValue base text 0
  | plain {n : Nat} : ¬takesPrefix base text → ¬autoZeros base text →
      NonemptyDigits (effectiveBase base) text n → MagnitudeValue base text n

inductive ReadsInteger (base : Nat) : List Char → Int → Prop where
  | signed {text digits : List Char} {negative : Bool} {n : Nat} : splitSign text = (negative, digits) →
      MagnitudeValue base digits n → ReadsInteger base text (signed negative n)

end Silmaril.Languages.Starlark.IntegerText
