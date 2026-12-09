module

public import Silmaril.Languages.Starlark.Binary64.ScientificFormat.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Binary64

/-- The two consecutive powers bounding a nonzero magnitude, using only
integer inequalities after clearing denominators. -/
inductive ScientificNormalizes (magnitude : Nat) : ScientificDecade → Prop where
  | atOrAboveOne {n : Nat} :
      decimalDenominator * 10 ^ n ≤ magnitude → magnitude < decimalDenominator * 10 ^ (n + 1) →
      ScientificNormalizes magnitude (.nonnegative n)
  | belowOne {n : Nat} :
      magnitude * 10 ^ n < decimalDenominator → decimalDenominator ≤ magnitude * 10 ^ (n + 1) →
      ScientificNormalizes magnitude (.negative n)

/-- A Euclidean decomposition and the position relative to its midpoint.
In the midpoint cases the selected integer is even. -/
inductive ScientificRounds (numerator denominator : Nat) : Nat → Prop where
  | down {q r : Nat} : numerator = q * denominator + r → r * 2 < denominator →
      ScientificRounds numerator denominator q
  | up {q r : Nat} : numerator = q * denominator + r → r < denominator → denominator < r * 2 →
      ScientificRounds numerator denominator (q + 1)
  | tieEven {q r : Nat} : numerator = q * denominator + r → r * 2 = denominator → q % 2 = 0 →
      ScientificRounds numerator denominator q
  | tieOdd {q r : Nat} : numerator = q * denominator + r → r * 2 = denominator → q % 2 = 1 →
      ScientificRounds numerator denominator (q + 1)

/-- Only a rounded coefficient of ten crosses into the next decade. -/
inductive ScientificCarries : Nat → Int → Nat → Int → Prop where
  | stays {digits : Nat} {exponent : Int} : decimalScale ≤ digits → digits < 10 * decimalScale →
      ScientificCarries digits exponent digits exponent
  | advances (exponent : Int) :
      ScientificCarries (10 * decimalScale) exponent decimalScale (exponent + 1)

/-- Zero is separate from the nonzero normalization and rounding rules.
In either case the rendered sign will come from the encoding, not the units. -/
inductive ScientificDigits : Nat → Nat → Int → Prop where
  | zero : ScientificDigits 0 0 0
  | nonzero {magnitude rounded digits : Nat} {exponent : Int} {decade : ScientificDecade} :
      ScientificNormalizes magnitude decade →
      ScientificRounds ((decade.ratio magnitude).1 * decimalScale) (decade.ratio magnitude).2 rounded →
      ScientificCarries rounded decade.exponent digits exponent →
      ScientificDigits magnitude digits exponent

inductive ScientificExponentText (upper : Bool) (exponent : Int) : String → Prop where
  | padded : exponent.natAbs < 10 →
      ScientificExponentText upper exponent ((if upper then "E" else "e") ++
        (if exponent < 0 then "-" else "+") ++ "0" ++ String.ofList (Nat.toDigits 10 exponent.natAbs))
  | full : 10 ≤ exponent.natAbs →
      ScientificExponentText upper exponent ((if upper then "E" else "e") ++
        (if exponent < 0 then "-" else "+") ++ String.ofList (Nat.toDigits 10 exponent.natAbs))

inductive ScientificFloatText (bits : UInt64) (upper : Bool) : String → Prop where
  | negativeInfinity : Decodes bits .negativeInfinity → ScientificFloatText bits upper "-inf"
  | positiveInfinity : Decodes bits .positiveInfinity → ScientificFloatText bits upper "+inf"
  | nan : Decodes bits .nan → ScientificFloatText bits upper "nan"
  | finite {units : Int} {digits : Nat} {exponent : Int} {suffix : String} :
      Decodes bits (.finite units) → ScientificDigits units.natAbs digits exponent →
      ScientificExponentText upper exponent suffix →
      ScientificFloatText bits upper (decimalFixedText (decide (2 ^ 63 ≤ bits.toNat)) digits ++ suffix)

end Silmaril.Languages.Starlark.Binary64
