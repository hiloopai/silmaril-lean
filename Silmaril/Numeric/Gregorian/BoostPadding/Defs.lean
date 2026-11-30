module

public import Silmaril.Numeric.Gregorian.DateConversionReferences.Defs
public import Init.Data.SInt

/-!
# Boost padding variants from Joffe's Article 1

Ben Joffe's [The Julian Map](https://www.benjoffe.com/fast-date) compares these
two modifications of the Boost routine from Neri and Schneider's
[supplement](https://doi.org/10.1002/spe.3172). The benchmark headers carry
BSL-1.0 and credit CrystalClear Software, Inc. (2002–2003).

* [Version 1](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/boost_benjoffe_1.hpp),
  SHA-256 `e7f754aa2aac8490fd2ff86ce7c446198748ec3aea12417053ce7a135c801c47`.
* [Version 2](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/boost_benjoffe_2.hpp),
  SHA-256 `c79e9d13c59ef3868cd421ebd33c64ea27963cb7fdc8512348ad806cf35401c1`.

Days are signed Unix epoch days. The source models use C++20 with 32-bit
`int` and `unsigned int`, 16-bit `unsigned short`, and 32- or 64-bit
`unsigned long`. A missing source result denotes signed arithmetic overflow.
A returned candidate can have invalid civil fields.
-/

@[expose] public section

namespace Silmaril.Numeric.Gregorian.BoostPadding

open DateConversionReferences
open DateConversionReferences.Internal (unsigned)

namespace Internal

abbrev u32 := unsigned 32

/-- The low 32 bits interpreted as a signed result under C++20 integral conversion. -/
def signed32 (x : Int) : Int := x.bmod 4294967296

/-- Day count from March 1 of astronomical year −4800. -/
def aligned (day : Int) : Int := day + 2472632

def paddedDay (a : Int) : Int :=
  let b := (4 * a + 3) / 146097
  a + b - b / 4

def paddedQuarterDay (a : Int) : Int :=
  let q := 4 * a + 3
  let b := q / 146097
  q + (4 * b - 4 * (b / 4))

def fields (y e : Int) : CivilDate :=
  let m := (5 * e + 2) / 153
  ⟨y - 4800 + m / 10, (m + 3 - 12 * (m / 10)).toNat,
    (e - (153 * m + 2) / 5 + 1).toNat⟩

def wordFields (y e : Int) : CivilDate :=
  let m := u32 (5 * e + 2) / 153
  ⟨signed32 (y - 4800 + m / 10), (u32 (m + 3 - 12 * (m / 10))).toNat,
    (u32 (e - u32 (153 * m + 2) / 5 + 1)).toNat⟩

/-- The signed complement of 3 is converted to UInt32 before the AND. -/
def clearLowTwo (b : Int) : Int := (b.toNat &&& 4294967292 : Nat)

/-- Year contribution with the March origin, before the inverse's epoch subtraction. -/
def yearDays (y : Int) : Int := 365 * y + y / 4 - y / 100 + y / 400

/-- The month subtraction and division have unsigned int operands. -/
def inverseMonthCarry (month : UInt32) : Int :=
  unsigned 16 (u32 (14 - (month.toNat : Int)) / 12)

/-- The inverse's first signed addition and following subtraction must both fit.
    The positive bias and nonnegative short make the other two bounds automatic. -/
def inverseSignedRange (year a : Int) : Prop :=
  year + 4800 < 2147483648 ∧ -2147483648 ≤ year + 4800 - a

instance (year a : Int) : Decidable (inverseSignedRange year a) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The short fields promote to signed int. Their products fit even at 65535.
    The uint32_t day makes the sum unsigned int before assignment to unsigned long.
    The final signed conversion only observes the low 32 bits of the unsigned long
    difference, on either supported long width. -/
def inverseWord (correction adjustment : Int) (year : Int32) (month day : UInt32) :
    Option Int :=
  let a := inverseMonthCarry month
  if inverseSignedRange year.toInt a then
    let y := unsigned 16 (year.toInt + 4800 - a)
    let m := unsigned 16 (u32 ((month.toNat : Int) + 12 * a - 3))
    let d := u32 ((day.toNat : Int) + (153 * m + 2) / 5 + yearDays y - correction)
    some (signed32 (d - adjustment))
  else none

end Internal

open _root_.Silmaril.Numeric.Gregorian.BoostPadding.Internal

/-- Version 1 pads in whole days and recovers the ordinal by subtracting the
    floored Julian year start. -/
def decode1 (day : Int) : CivilDate :=
  let c := paddedDay (aligned day)
  let y := (4 * c + 3) / 1461
  fields y (c - (1461 * y) / 4)

/-- Version 2 pads in quarter-days and divides the residual by four. -/
def decode2 (day : Int) : CivilDate :=
  let c := paddedQuarterDay (aligned day)
  let y := c / 1461
  fields y ((c - 1461 * y) / 4)

/-- Version 1 with signed input addition and unsigned forward arithmetic. -/
def decodeWord1 (day : Int32) : Option CivilDate :=
  let n := day.toInt + 2472632
  if n < 2147483648 then
    let a := u32 n
    let b := u32 (4 * a + 3) / 146097
    let c := u32 (a + b - b / 4)
    let y := u32 (4 * c + 3) / 1461
    let e := u32 (c - u32 (1461 * y) / 4)
    some (wordFields y e)
  else none

/-- Version 2 with signed input additions and the promoted complement mask.
    Both input additions have positive offsets, so the final upper bound
    also ensures the first sum fits. -/
def decodeWord2 (day : Int32) : Option CivilDate :=
  let n := day.toInt + 32044 + 2440588
  if n < 2147483648 then
    let a := u32 n
    let a2 := u32 (4 * a + 3)
    let b := a2 / 146097
    let c := u32 (a2 + (4 * b - clearLowTwo b))
    let y := c / 1461
    let e := u32 (c - u32 (1461 * y)) / 4
    some (wordFields y e)
  else none

/-- Inclusive interval on which both forward padding paths fit in UInt32. -/
def DayRange (day : Int) : Prop := -2472632 ≤ day ∧ day ≤ 1071247143

instance (day : Int) : Decidable (DayRange day) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Both integer inverses use the normalized Boost formula. Version 1 moves
    32044 from the accumulator correction into the epoch subtraction. -/
def encode (date : CivilDate) : Int := Boost.julianDay date - Boost.unixJulianDay

/-- Version 1's inverse, with the March-aligned subtraction. -/
def encodeWord1 (year : Int32) (month day : UInt32) : Option Int :=
  inverseWord 1 2472632 year month day

/-- Version 2's inverse, with ordinary Boost's Julian-day subtraction. -/
def encodeWord2 (year : Int32) (month day : UInt32) : Option Int :=
  inverseWord 32045 2440588 year month day

/-- The biased March year lies in the range of unsigned short. For valid
    dates this covers −4800-03-01 through 60736-02-29 inclusive. -/
def DateRange (date : CivilDate) : Prop :=
  let y := date.year + 4800 - (14 - (date.month : Int)) / 12
  0 ≤ y ∧ y < 65536

instance (date : CivilDate) : Decidable (DateRange date) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Silmaril.Numeric.Gregorian.BoostPadding
