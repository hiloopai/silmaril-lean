module

public import Silmaril.Languages.Starlark.Binary64.DecimalFormat.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Binary64

/-- Find a Euclidean decomposition of the exact scaled magnitude.
The remainder selects the nearer integer, choosing the even one at a tie. -/
inductive DecimalRounds (magnitude : Nat) : Nat → Prop where
  | down {quotient remainder : Nat} :
      magnitude * decimalScale = quotient * decimalDenominator + remainder →
      remainder * 2 < decimalDenominator →
      DecimalRounds magnitude quotient
  | up {quotient remainder : Nat} :
      magnitude * decimalScale = quotient * decimalDenominator + remainder →
      remainder < decimalDenominator → decimalDenominator < remainder * 2 →
      DecimalRounds magnitude (quotient + 1)
  | tieEven {quotient remainder : Nat} :
      magnitude * decimalScale = quotient * decimalDenominator + remainder →
      remainder * 2 = decimalDenominator → quotient % 2 = 0 →
      DecimalRounds magnitude quotient
  | tieOdd {quotient remainder : Nat} :
      magnitude * decimalScale = quotient * decimalDenominator + remainder →
      remainder * 2 = decimalDenominator → quotient % 2 = 1 →
      DecimalRounds magnitude (quotient + 1)

inductive DecimalFloatText (bits : UInt64) : Bool → String → Prop where
  | negativeInfinity {upper : Bool} : Decodes bits .negativeInfinity → DecimalFloatText bits upper "-inf"
  | positiveInfinity {upper : Bool} : Decodes bits .positiveInfinity → DecimalFloatText bits upper "+inf"
  | nan {upper : Bool} : Decodes bits .nan → DecimalFloatText bits upper "nan"
  | fixed {units : Int} {rounded : Nat} :
      Decodes bits (.finite units) → DecimalRounds units.natAbs rounded →
      DecimalFloatText bits false (decimalFixedText (decide (2 ^ 63 ≤ bits.toNat)) rounded)
  | upper {units : Int} : Decodes bits (.finite units) → DecimalFloatText bits true "%F"

end Silmaril.Languages.Starlark.Binary64
