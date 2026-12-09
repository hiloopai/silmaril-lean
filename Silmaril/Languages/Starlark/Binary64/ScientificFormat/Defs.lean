module

public import Silmaril.Languages.Starlark.Binary64.DecimalFormat.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Binary64

/-- The exponent before rounding. `negative n` denotes `-(n+1)`. -/
inductive ScientificDecade where
  | nonnegative (n : Nat)
  | negative (n : Nat)

def ScientificDecade.exponent : ScientificDecade → Int
  | .nonnegative n => Int.ofNat n
  | .negative n => Int.negSucc n

/-- The exact, normalized ratio for a nonzero magnitude in binary64 units. -/
def ScientificDecade.ratio (magnitude : Nat) : ScientificDecade → Nat × Nat
  | .nonnegative n => (magnitude, decimalDenominator * 10 ^ n)
  | .negative n => (magnitude * 10 ^ (n + 1), decimalDenominator)

/-- Count the steps of multiplying `lower` by ten that stay within `upper`. -/
def decadeSteps (upper lower : Nat) (positive : 0 < lower) : Nat :=
  if fits : lower * 10 ≤ upper then
    decadeSteps upper (lower * 10) (by omega) + 1
  else 0
termination_by upper + 1 - lower
decreasing_by omega

set_option exponentiation.threshold 1100 in
/-- Locate the decade by exact comparisons, without using a host logarithm.
Below one, find the last power for which the scaled magnitude is strictly
below the denominator, then take one more step. -/
def scientificDecade (magnitude : Nat) (positive : 0 < magnitude) : ScientificDecade :=
  if decimalDenominator ≤ magnitude then
    .nonnegative (decadeSteps magnitude decimalDenominator (Nat.two_pow_pos 1074))
  else .negative (decadeSteps (decimalDenominator - 1) magnitude positive)

def scientificRounded (magnitude : Nat) (decade : ScientificDecade) : Nat :=
  let (numerator, denominator) := decade.ratio magnitude
  roundNearestEven (numerator * decimalScale) denominator

def scientificCarry (rounded : Nat) (exponent : Int) : Nat × Int :=
  if rounded = 10 * decimalScale then (decimalScale, exponent + 1) else (rounded, exponent)

def scientificExponentText (upper : Bool) (exponent : Int) : String :=
  (if upper then "E" else "e") ++ (if exponent < 0 then "-" else "+") ++
    (if exponent.natAbs < 10 then "0" else "") ++ String.ofList (Nat.toDigits 10 exponent.natAbs)

def scientificDigits (magnitude : Nat) : Nat × Int :=
  if h : 0 < magnitude then
    let decade := scientificDecade magnitude h
    scientificCarry (scientificRounded magnitude decade) decade.exponent
  else (0, 0)

def scientificFloatText (upper : Bool) (bits : UInt64) : String :=
  match decode bits with
  | .negativeInfinity => "-inf"
  | .positiveInfinity => "+inf"
  | .nan => "nan"
  | .finite units =>
    let (digits, exponent) := scientificDigits units.natAbs
    decimalFixedText (decide (2 ^ 63 ≤ bits.toNat)) digits ++ scientificExponentText upper exponent

end Silmaril.Languages.Starlark.Binary64
