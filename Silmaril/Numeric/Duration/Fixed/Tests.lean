module

import Silmaril.Numeric.Duration.Fixed.Thms

namespace Silmaril.Numeric.Duration.Fixed

open Timestamp (Ticks)

private def ns := Period.ofUnit .nanosecond
private def us := Period.ofUnit .microsecond
private def ms := Period.ofUnit .millisecond
private def halfNs : Period := ⟨1, 2, by decide, by decide⟩
private def signed := Representation.unbounded .signed
private def nonnegative := Representation.unbounded .nonnegative
private def negative : Value ns signed := ⟨-1500, by decide +kernel⟩

example : negative.convert us signed .exact = .error .precisionLoss := rfl
example : (negative.convert us signed .floor).map Value.ticks = .ok (-2) := rfl
example : (negative.convert us signed .ceiling).map Value.ticks = .ok (-1) := rfl
example : (negative.convert us signed .towardZero).map Value.ticks = .ok (-1) := rfl

private def minusOne : Value ns signed := ⟨-1, by decide +kernel⟩

-- The sign policy checks the stored count after rounding.
example : (minusOne.convert us nonnegative .towardZero).map Value.ticks = .ok 0 := rfl
example : minusOne.convert us nonnegative .floor = .error .outOfRange := rfl
example : minusOne.convert us nonnegative .exact = .error .precisionLoss := rfl

private def fractional : Value halfNs signed := ⟨3, by decide +kernel⟩
private def anotherFraction : Value halfNs signed := ⟨1, by decide +kernel⟩

-- Neither operand is integral in nanoseconds. Their sum is exact.
example : fractional.convert ns signed .exact = .error .precisionLoss := rfl
example : (fractional.compose anotherFraction ns signed .exact).map Value.ticks = .ok 2 := by
  rfl

private def custom : Representation := ⟨.signed, some ⟨-3, 1, by decide⟩⟩

example : (fractional.convert ns custom .floor).map Value.ticks = .ok 1 := rfl
example : fractional.convert ns custom .ceiling = .error .outOfRange := rfl

private def bounded := Representation.int64
private def top : Value ns bounded := ⟨Int64.maxValue.toInt, by decide +kernel⟩
private def bottom : Value ns bounded := ⟨Int64.minValue.toInt, by decide +kernel⟩
private def one : Value ns bounded := ⟨1, by decide +kernel⟩
private def negOne : Value ns bounded := ⟨-1, by decide +kernel⟩

example : top.add one = .error .outOfRange := rfl
example : bottom.add negOne = .error .outOfRange := rfl
example : (top.add bottom).map Value.ticks = .ok (-1) := rfl
example : (ofTicks ns bounded Int64.minValue.toInt).map Value.ticks = .ok Int64.minValue.toInt := by
  rfl
example : (ofTicks ns bounded Int64.maxValue.toInt).map Value.ticks = .ok Int64.maxValue.toInt := by
  rfl

private def maxMS : Value ms bounded := ⟨Int64.maxValue.toInt, by decide +kernel⟩

example : maxMS.convert ns bounded .exact = .error .outOfRange := rfl
example : maxMS.compose one ns bounded .exact = .error .outOfRange := rfl

example : (between (⟨-1⟩ : Ticks .utcInstant .second) (⟨1⟩ : Ticks .utcInstant .millisecond)
    ms signed .exact).map Value.ticks = .ok 1001 := rfl

end Silmaril.Numeric.Duration.Fixed
