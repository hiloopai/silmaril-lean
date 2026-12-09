module

public import Silmaril.Languages.Starlark.Binary64.GeneralFormat.Defs
public import Silmaril.Languages.Starlark.Binary64.ScientificFormat.Operational.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Binary64

/-- A decimal point occurs in a scientific significand only if it has a tail. -/
inductive GeneralMantissas : List Char → String → Prop where
  | single (digit : Char) : GeneralMantissas [digit] (String.singleton digit)
  | multiple (first next : Char) (rest : List Char) :
      GeneralMantissas (first :: next :: rest) (String.ofList (first :: '.' :: next :: rest))

/-- Notation is chosen from the exponent of the *selected* digit sequence.
The fixed rules place the point using digit counts, not the executable split. -/
inductive GeneralLayouts (upper : Bool) : List Char → Int → String → Prop where
  | scientific {digits : List Char} {point : Int} {mantissa suffix : String} :
      (point - 1 < -4 ∨ 6 ≤ point - 1) → GeneralMantissas digits mantissa →
      ScientificExponentText upper (point - 1) suffix →
      GeneralLayouts upper digits point (mantissa ++ suffix)
  | leading {digits : List Char} {point : Int} {zeros : Nat} :
      -4 ≤ point - 1 → point = -(zeros : Int) →
      GeneralLayouts upper digits point ("0." ++ String.ofList (List.replicate zeros '0') ++ String.ofList digits)
  | interior {whole fraction : List Char} {point : Int} :
      whole ≠ [] → fraction ≠ [] → point = (whole.length : Int) → point - 1 < 6 →
      GeneralLayouts upper (whole ++ fraction) point (String.ofList whole ++ "." ++ String.ofList fraction)
  | trailing {digits : List Char} {point : Int} {zeros : Nat} :
      0 < point → point - 1 < 6 → point = (digits.length : Int) + zeros →
      GeneralLayouts upper digits point (String.ofList digits ++ String.ofList (List.replicate zeros '0') ++ ".0")

inductive GeneralDecimalTexts (upper : Bool) (selected : GeneralDecimal) : String → Prop where
  | zero : selected.coefficient = 0 →
      GeneralDecimalTexts upper selected ((if selected.negative then "-" else "") ++ "0.0")
  | nonzero {digits : List Char} {body : String} : 0 < selected.coefficient →
      digits = Nat.toDigits 10 selected.coefficient →
      GeneralLayouts upper digits ((digits.length : Int) + selected.exponent) body →
      GeneralDecimalTexts upper selected ((if selected.negative then "-" else "") ++ body)

inductive GeneralFloatText (bits : UInt64) (upper : Bool) : String → Prop where
  | finite {selected : GeneralDecimal} {text : String} :
      generalCandidate bits = some selected → GeneralDecimalTexts upper selected text →
      GeneralFloatText bits upper text
  | infinity : abs bits = 0x7ff0000000000000 →
      GeneralFloatText bits upper (if 2 ^ 63 ≤ bits.toNat then "-inf" else "+inf")
  | nan : 0x7ff0000000000000 < (abs bits).toNat → GeneralFloatText bits upper "nan"

end Silmaril.Languages.Starlark.Binary64
