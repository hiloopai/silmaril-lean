module

-- Expose the derived equality for Except to kernel reduction in these tests.
import all Batteries.Data.Except
import Silmaril.Numeric.FixedPoint.Arithmetic.Thms

open Silmaril.Numeric.FixedPoint

private def whole : Format := ⟨.i4, 0, by decide⟩
private def quarters : Format := ⟨.i8, 2, by decide⟩
private def w (r : Int) := Number.ofRawWrapping whole r
private def q (r : Int) := Number.ofRawWrapping quarters r
private def u (r : Int) := Number.ofRawWrapping .uq0_8 r

-- Signed minimum and unsigned underflow. Widening the target can retain the exact result.
example : (w (-8)).neg whole .towardZero = .error .overflow := by decide +kernel
example : (w (-8)).abs whole .towardZero .wrapping = .ok (w (-8)) := by decide +kernel
example : (w (-8)).abs whole .towardZero .saturating = .ok (w 7) := by decide +kernel
example : (w (-8)).neg quarters .towardZero = .ok (q 32) := by decide +kernel
example : (u 1).sub (u 2) .uq0_8 .towardZero = .error .overflow := by decide +kernel
example : (u 1).sub (u 2) .uq0_8 .towardZero .wrapping = .ok (u 255) := by decide +kernel
example : (u 1).neg .uq0_8 .towardZero .saturating = .ok (u 0) := by decide +kernel

-- Mixed scales and equality. No conversion before comparison or addition.
example : (q 2).compareValue (u 128) = .eq := by decide +kernel
example : (q 1).compareValue (u 1) = .gt := by decide +kernel
example : w (-1) < w 0 := by decide +kernel
example : (q 2).add (u 128) whole .nearestTiesToEven = .ok (w 1) := by decide +kernel
example : (w 7).add (q 2) whole .nearestTiesToEven = .error .overflow := by decide +kernel

-- A rounded product would lose the half. An intermediate overflow can also cancel.
example : (q 4).mul (u 128) whole .nearestTiesToEven = .ok (w 0) := by decide +kernel
example : (q 4).fma (u 128) (w 1) whole .nearestTiesToEven = .ok (w 2) := by decide +kernel
example : (w 7).fma (w 2) (w (-7)) whole .towardZero = .ok (w 7) := by decide +kernel
example : (q (-3)).mul (u 128) quarters .nearestTiesToEven = .ok (q (-2)) := by decide +kernel

-- Q1.15 × Q1.15 has an exact Q2.30 product even at (-1) × (-1).
private def min15 := Number.ofRawWrapping .q1_15 (-32768)
private def wide : Format := ⟨.i32, 30, by decide⟩
example : min15.mul min15 wide .nearestTiesToEven = .ok (Number.ofRawWrapping wide 1073741824) :=
  by decide +kernel
example : min15.mul min15 .q1_31 .nearestTiesToEven = .error .overflow := by decide +kernel

-- Integer accumulation at the product scale. The first term alone exceeds the target.
private def terms := [(w 7, q 8), (w (-7), q 8), (w 1, q 2), (w 1, q 2)]
example : Number.dotRaw terms = 4 := by decide +kernel
example : Number.dot terms whole .nearestTiesToEven = .ok (w 1) := by decide +kernel
example : Number.dot ([] : List (Number whole × Number quarters)) whole .towardZero =
    .ok (w 0) := by decide +kernel

-- Zero divisors remain errors even for the total storage policies.
example : (w 0).div (q 0) whole .towardZero .wrapping = .error .divisionByZero := by decide +kernel
example : (u 0).recip whole .towardZero .saturating = .error .divisionByZero := by decide +kernel
example : (w (-8)).div (w (-1)) whole .towardZero = .error .overflow := by decide +kernel
example : (w 1).div (q (-12)) quarters .towardNegative = .ok (q (-2)) := by decide +kernel
example : (q 1).div (w 2) .uq0_8 .nearestTiesToEven = .ok (u 32) := by decide +kernel
example : (w 3).recip .uq0_8 .nearestTiesToEven = .ok (u 85) := by decide +kernel

-- Integral rounding uses unit spacing even when the target has fractional bits.
example : (q (-10)).roundInt .nearestTiesToAway = -3 := by decide +kernel
example : (q (-10)).integral quarters .nearestTiesToEven = .ok (q (-8)) := by decide +kernel
example : (u 255).integral .uq0_8 .towardPositive = .error .overflow := by decide +kernel

-- Irrational roots, exact squares, a squared midpoint and invalid inputs.
example : (w 2).sqrt quarters .nearestTiesToEven = .ok (q 6) := by decide +kernel
example : (w 2).sqrt quarters .towardNegative = .ok (q 5) := by decide +kernel
example : (q 25).sqrt whole .nearestTiesToEven = .ok (w 2) := by decide +kernel
example : (q 25).sqrt whole .nearestTiesToAway = .ok (w 3) := by decide +kernel
example : (u 64).sqrt .uq0_8 .towardPositive = .ok (u 128) := by decide +kernel
example : (w 0).sqrt whole .towardZero = .ok (w 0) := by decide +kernel
example : (w 1).sqrt .uq0_8 .towardZero = .error .overflow := by decide +kernel
example : (q (-1)).sqrt whole .towardZero .saturating = .error .negativeSqrt := by decide +kernel

/-- info: 'Silmaril.Numeric.FixedPoint.Number.dot_checked_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Number.dot_checked_iff

/-- info: 'Silmaril.Numeric.FixedPoint.Number.sqrt_nearest_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Number.sqrt_nearest_error
