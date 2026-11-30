module

import Silmaril.Numeric.FastWeekday.Thms
meta import Silmaril.Numeric.FastWeekday.Defs
meta import Silmaril.Numeric.DayIndex.Defs

namespace Silmaril.Numeric.FastWeekday.Tests

private def agreesAt (encoding : Encoding) (run : DayIndex → Int) (day : DayIndex) : Bool :=
  encoding.toISO? (run day) == some (DayIndex.weekday day)

private def endpoints (encoding : Encoding) (run : DayIndex → Int) (range : InputRange) : Bool :=
  agreesAt encoding run range.lower && agreesAt encoding run range.upper

private def variants : List Generated32 := [.narrow, .widen, .v1, .medium, .v2, .v3]

#guard variants.all fun variant =>
  [Encoding.sundayZero, .iso].all fun encoding =>
    endpoints encoding (variant.run encoding) (variant.inputRange encoding)

#guard [Encoding.sundayZero, .iso].all fun encoding =>
  endpoints encoding (simple encoding) int32Range &&
  endpoints encoding (narrow64 encoding) (narrow64Range encoding) &&
  endpoints encoding (v1_64 encoding) int64Range

#guard endpoints .sundayZero hinnant32 int32AddFourRange
#guard [-6, -5, -4, -3, 0].all (agreesAt .sundayZero hinnant32)
#guard endpoints .sundayZero neri32 int32Range
#guard endpoints .sundayZero neri32Compiled int32AddFourRange
#guard endpoints .sundayZero neri64 int64Range
#guard neri64Harness Int32.minValue == 2 && neri64Harness Int32.maxValue == 5
#guard endpoints .sundayZero v2Arm int32Range
#guard endpoints .sundayZero v3X86 int32Range
#guard [SparksWidth.bits16, .bits32, .bits64].all fun width =>
  endpoints .sundayZero width.run width.inputRange
#guard endpoints .sundayZero firstAttempt int32Range

-- Adjacent failures at both ends of the bounded source profiles.
example : Generated32.narrow.run .sundayZero (-89434797) = 7 ∧
    Generated32.narrow.run .sundayZero 89522176 = 7 := by decide

example : Generated32.narrow.run .iso (-89478490) = 0 ∧
    Generated32.narrow.run .iso 89478490 = 0 := by decide

example : Generated32.medium.run .sundayZero (-537133056) = 7 ∧
    Generated32.medium.run .sundayZero 536608775 = 7 := by decide

example : Generated32.medium.run .iso (-536870912) = 0 ∧
    Generated32.medium.run .iso 536870919 = 0 := by decide

-- The positive bit pattern of the ISO V2 shift is interpreted as signed Int32.
example : ((((4 : Int32) <<< (16 : Int32)) / (7 : Int32)) <<< (16 : Int32)).toInt = v2IsoMultiplier := by decide

example : narrow64 .sundayZero (-230471710930685137) = 7 ∧
    narrow64 .sundayZero 230696890912053659 = 7 := by decide

example : narrow64 .iso (-230584300921369398) = 0 ∧
    narrow64 .iso 230584300921369398 = 0 := by decide

-- Other out-of-range inputs produce a valid code for a different weekday.
example : Encoding.sundayZero.toISO? (Generated32.narrow.run .sundayZero (-2147483648)) = some 7 ∧
    DayIndex.weekday (-2147483648) = 2 := by decide

example : Encoding.sundayZero.toISO? 7 = none ∧ Encoding.iso.toISO? 0 = none := by decide

end Silmaril.Numeric.FastWeekday.Tests
