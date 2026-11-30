module

public import Silmaril.Numeric.Gregorian.ISODate.Defs

/-! # Joffe's January-coordinate kernels

The ordinal and day-of-month fields are one-based. See the accompanying
proof note for source pins and the interpretation of each finite-width profile.
-/

@[expose] public section

namespace Silmaril.Numeric.Gregorian.JoffeJanuary

/-- A century can use the low four bits once divisibility by 100 is known. -/
def centuryLeap (year : Int) : Bool :=
  decide (year % (if year % 100 = 0 then 16 else 4) = 0)

/-- Divisibility by 25 suffices to choose the mask when the other test checks
the two low bits. -/
def quarterCenturyLeap (year : Int) : Bool :=
  decide (year % (if year % 25 = 0 then 16 else 4) = 0)

namespace Internal

/-- The unsigned residue models wrapping after the multiply and add. The final
power-of-two remainder observes the source's low-bit or divisibility check. -/
def reciprocalLeap (year width mul inputBias outputBias cutoff : Int) : Bool :=
  decide (year % (if ((year + inputBias) * mul + outputBias) % width < cutoff then 16 else 4) = 0)

end Internal

open Silmaril.Numeric.Gregorian.JoffeJanuary.Internal (reciprocalLeap)

/-- Joffe's pinned i16 reciprocal, with the intended 16-bit product residue. -/
def fuzzy16 (year : Int16) : Bool :=
  reciprocalLeap year.toInt 65536 23593 32700 0 2622

/-- Joffe's pinned i32 reciprocal. -/
def fuzzy32 (year : Int32) : Bool :=
  reciprocalLeap year.toInt 4294967296 42949673 2147483600 0 171798692

/-- Joffe's pinned i64 reciprocal. -/
def fuzzy64 (year : Int64) : Bool :=
  reciprocalLeap year.toInt 18446744073709551616 1106804644422573097
    9223372036854775800 0 737869762948382065

/-- The unsigned i32 benchmark profile omits the signed input bias. -/
def fuzzyUnsigned32 (year : UInt32) : Bool :=
  reciprocalLeap (year.toNat : Int) 4294967296 42949673 0 0 171798692

/-- The article's manually unrolled Drepper variant, in wrapping UInt32
arithmetic. The signed multiplier represents the same low 32 bits. -/
def unrolled32 (year : Int32) : Bool :=
  reciprocalLeap year.toInt 4294967296 (-1030792151) 0 85899345 171798691

/-- Neri's i16 `mcomp`, `mcomp1` and `mcomp2` after expressing their
zero-remainder and low-bit tests in the same coordinates. -/
def neri16 (year : Int16) : Bool :=
  reciprocalLeap year.toInt 4294967296 42949673 536870800 0 42949669

/-- Hüffner's 32-bit multiply and mask, with unsigned comparison. -/
def huffner32 (year : BitVec 32) : Bool :=
  ((year * 1073750999) &&& 3221352463) ≤ 126976

/-- Hüffner's 64-bit multiply and mask, with unsigned comparison. -/
def huffner64 (year : BitVec 64) : Bool :=
  ((year * 4611686019114582671) &&& 13835058121854156815) ≤ 66571993088

/-- The article's signed i16 Hüffner wrapper, with a 400-year bias. -/
def huffner16 (year : Int16) : Bool :=
  huffner32 (BitVec.ofInt 32 (year.toInt + 32800))
/-- The magnitude wrapper uses the 64-bit kernel, including at `Int32.minValue`. -/
def huffnerAbs32 (year : Int32) : Bool :=
  huffner64 (BitVec.ofNat 64 year.toInt.natAbs)

/-- The source uses scale 1 on ARM and scale 2 on the other branch. -/
inductive MonthScale where
  | arm
  | other

namespace Internal

def scaleFactor : MonthScale → Nat
  | .arm => 1
  | .other => 2

def februaryEnd (leap : Bool) : Nat := if leap then 60 else 59

def numerator (scale : MonthScale) (januaryFebruary : Bool) (ordinal : Nat) (leap : Bool) : Nat :=
  let s := scaleFactor scale
  let step := 1071 * s
  let divisor := 32768 * s
  let phase := divisor - 439 * s
  ordinal * step + if januaryFebruary then phase else if leap then phase + step else phase + 2 * step

def monthDay (scale : MonthScale) (num : Nat) : Nat × Nat :=
  let s := scaleFactor scale
  (num / (32768 * s), num % (32768 * s) / (1071 * s) + 1)

def monthDayWord (scale : MonthScale) (ordinal : Nat) (leap : Bool) : Nat × Nat :=
  monthDay scale ((numerator scale (ordinal ≤ februaryEnd leap) ordinal leap) % 4294967296)

def prattMonthDay (ordinal : Nat) (leap : Bool) : Nat × Nat :=
  let early := ordinal ≤ februaryEnd leap
  let o := if early then ordinal else ordinal - februaryEnd leap
  let m := (o * 268 + 8031) / 8192
  let preceding := (m * 3917 - 3866) / 128
  (m + if early then 0 else 2, o - preceding)

end Internal

open Silmaril.Numeric.Gregorian.JoffeJanuary.Internal (februaryEnd monthDay monthDayWord numerator prattMonthDay)

/-- The isolated C++ kernel with its UInt32 numerator; the year passes through unchanged. -/
def ordinalToCivil (scale : MonthScale) (date : OrdinalDate) (leap : Bool) : CivilDate :=
  let (month, day) := monthDayWord scale date.ordinal leap
  ⟨date.year, month, day⟩

/-- The printed draft uses a strict cutoff. This is a separate candidate. -/
def printedOrdinalToCivil (scale : MonthScale) (date : OrdinalDate) (leap : Bool) : CivilDate :=
  let (month, day) := monthDay scale (numerator scale (date.ordinal < februaryEnd leap) date.ordinal leap)
  ⟨date.year, month, day⟩

/-- Jacob Pratt's final fixed-point ordinal-to-month/day formula. -/
def prattOrdinalToCivil (date : OrdinalDate) (leap : Bool) : CivilDate :=
  let (month, day) := prattMonthDay date.ordinal leap
  ⟨date.year, month, day⟩

/-- The common observation for day-to-ordinal decoders. -/
def ordinalWithLeap (day : Int) : OrdinalDate × Bool :=
  let date := OrdinalDate.ofEpochDay day
  (date, isLeapYear date.year)

/-- The inclusive fast32 interval in the draft. -/
def Fast32InRange (day : Int) : Prop :=
  -869850215 ≤ day ∧ day ≤ 869848022

namespace Internal

/-- With wrapping enabled, the bias and Julian day use the source unsigned
width and the products use twice that width. In both models the year is
observed as signed low 32 bits. -/
def decode (wrap : Bool) (day eras radix centuryMul centuryShift centuryCut yearMul yearShift : Int) :
    OrdinalDate × Bool :=
  let narrow := fun v => if wrap then v % radix else v
  let wide := fun v => if wrap then v % (radix * radix) else v
  let x := narrow (day + 146097 * eras + 719528)
  let cn := wide (x * centuryMul) / centuryShift
  let c := cn / radix
  let julianYear := c % 4 = 0 ∨ cn % radix > centuryCut
  let jul := narrow (x - c / 4 + c)
  let yn := wide (jul * yearMul) / yearShift
  let y := yn / radix
  let ordinal := (yn % radix * 1461) / (4 * radix) + if julianYear then 1 else 0
  (⟨(Int32.ofInt (y - 400 * eras)).toInt, ordinal.toNat⟩,
    decide (y % 4 = 0 ∧ julianYear))

end Internal

/-- The pinned fast32 day-to-ordinal arithmetic on a signed Int32 Unix day. -/
def ordinalFast32 (day : Int32) : OrdinalDate × Bool :=
  Internal.decode true day.toInt 5949 4294967296 3853261555 32768 42920275 3010298776 256

/-- The pinned fast64 day-to-ordinal arithmetic still takes a signed Int32 Unix day. -/
def ordinalFast64 (day : Int32) : OrdinalDate × Bool :=
  Internal.decode true day.toInt 5000000000 18446744073709551616 505054698555331 1
    184341179655139940 50504432782230121 1

/-- The pinned time-rs comparator needs its rebased quarter-day to fit in UInt32. -/
def TimeRsInRange (day : Int) : Prop :=
  0 ≤ day + 365961968 ∧ day + 365961968 ≤ 1073741823

/-- The pinned C++ ordinal time-rs wrapper around a March decoder. -/
def timeRsOrdinal (day : Int32) : OrdinalDate × Bool :=
  let n := (day.toInt + 365961968) % 4294967296
  let n₁ := (4 * n + 3) % 4294967296
  let c := n₁ / 146097
  let n₂ := 4 * (n₁ % 146097 / 4) + 3
  let p := 2939745 * n₂
  let z := p / 4294967296
  let t := p % 4294967296 / 2939745 / 4
  let j : Int := if t ≥ 306 then 1 else 0
  let year := (Int32.ofInt (100 * c + z - 1000000 + j)).toInt
  let leap := centuryLeap year
  let ordinal := if t ≥ 306 then t - 305 else t + 60 + (if leap then 1 else 0)
  (⟨year, ordinal.toNat⟩, leap)

end Silmaril.Numeric.Gregorian.JoffeJanuary
