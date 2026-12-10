module

public import Silmaril.Numeric.Gregorian.Defs

/-! # Gregorian conversion references from Ben Joffe's fast-date series

The mathematical formulas use unbounded integers. The fixed-width models
spell unsigned C++ arithmetic as reduction modulo the word size and interpret
signed conversions as two's complement. Checked entry points guard dates or
day counts before evaluating the source expressions. See
`docs/projects/numerics/gregorian-date-conversion-references.md` for source pins.
-/

@[expose] public section

namespace Silmaril.Numeric.Gregorian.DateConversionReferences

namespace Internal

/-- Unsigned conversion or arithmetic at the indicated C++ width. -/
def unsigned (bits : Nat) (x : Int) : Int := x % (2 ^ bits)

/-- Two's-complement interpretation of a 32-bit result. -/
def signed32 (x : Int) : Int :=
  let low := unsigned 32 x
  if low < 2147483648 then low else low - 4294967296

/-- Year of the March-to-February calendar containing this date. -/
def marchYear (date : CivilDate) : Int := date.year - if date.month ≤ 2 then 1 else 0

end Internal

open _root_.Silmaril.Numeric.Gregorian.DateConversionReferences.Internal

namespace Boost

/-- The integral Julian day number at the Unix epoch. -/
def unixJulianDay : Int := 2440588

/-- The bounds of Boost's constrained `greg_year` type. -/
def DateRange (date : CivilDate) : Prop := 1400 ≤ date.year ∧ date.year ≤ 9999

instance (date : CivilDate) : Decidable (DateRange date) :=
  inferInstanceAs (Decidable (1400 ≤ date.year ∧ date.year ≤ 9999))

/-- Epoch-day image of Boost's supported dates, through 9999-12-31 inclusive. -/
def DayRange (day : Int) : Prop := -208188 ≤ day ∧ day < 2932897

instance (day : Int) : Decidable (DayRange day) :=
  inferInstanceAs (Decidable (-208188 ≤ day ∧ day < 2932897))

/-- Mathematical form of `day_number`, returning an integral Julian day. -/
def julianDay (date : CivilDate) : Int :=
  let a := (14 - (date.month : Int)) / 12
  let y := date.year + 4800 - a
  let m := (date.month : Int) + 12 * a - 3
  date.day + (153 * m + 2) / 5 + 365 * y + y / 4 - y / 100 + y / 400 - 32045

/-- Mathematical form of `from_day_number`, with a Unix epoch-day input. -/
def decode (day : Int) : CivilDate :=
  let a := day + unixJulianDay + 32044
  let b := (4 * a + 3) / 146097
  let c := a - (146097 * b) / 4
  let d := (4 * c + 3) / 1461
  let e := c - (1461 * d) / 4
  let m := (5 * e + 2) / 153
  ⟨100 * b + d - 4800 + m / 10, (m + 3 - 12 * (m / 10)).toNat,
    (e - (153 * m + 2) / 5 + 1).toNat⟩

/-- `day_number` with 16-bit unsigned shorts and 32-bit promoted signed
    operands. The unsigned long accumulator is modeled at its 32-bit width.
    The result is the normalized Unix epoch day. -/
def encodeCpp? (date : CivilDate) : Option Int :=
  if date.Valid ∧ DateRange date then
    let a := unsigned 16 ((14 - (date.month : Int)).tdiv 12)
    let y := unsigned 16 (date.year + 4800 - a)
    let m := unsigned 16 ((date.month : Int) + 12 * a - 3)
    let j := unsigned 32 (date.day + (153 * m + 2).tdiv 5 + 365 * y +
      y.tdiv 4 - y.tdiv 100 + y.tdiv 400 - 32045)
    some (j - unixJulianDay)
  else none

/-- `from_day_number` for the concrete Gregorian calendar's unsigned
    32-bit day type. The outputs pass through unsigned short before construction. -/
def decodeCpp? (day : Int) : Option CivilDate :=
  if DayRange day then
    let j := unsigned 32 (day + unixJulianDay)
    let a := unsigned 32 (j + 32044)
    let b := unsigned 32 (4 * a + 3) / 146097
    let c := unsigned 32 (a - unsigned 32 (146097 * b) / 4)
    let d := unsigned 32 (4 * c + 3) / 1461
    let e := unsigned 32 (c - unsigned 32 (1461 * d) / 4)
    let m := unsigned 32 (5 * e + 2) / 153
    some ⟨unsigned 16 (unsigned 32 (100 * b + d - 4800 + m / 10)),
      (unsigned 16 (unsigned 32 (m + 3 - 12 * (m / 10)))).toNat,
      (unsigned 16 (unsigned 32 (e - unsigned 32 (153 * m + 2) / 5 + 1))).toNat⟩
  else none

end Boost

namespace NeriSchneider

/-- The supplement shifts by 82 Gregorian eras before unsigned arithmetic. -/
def yearShift : Int := 32800

/-- Day offset from the Unix epoch to the shifted March origin. -/
def dayShift : Int := 12699422

/-- The supplement's dates from −32800-03-01 through 2906945-02-28. -/
def DateRange (date : CivilDate) : Prop := -32800 ≤ marchYear date ∧ marchYear date ≤ 2906944

instance (date : CivilDate) : Decidable (DateRange date) :=
  inferInstanceAs (Decidable (-32800 ≤ marchYear date ∧ marchYear date ≤ 2906944))

/-- Epoch-day image of the supplement's advertised input dates for encoding. -/
def EncodeDayRange (day : Int) : Prop := -12699422 ≤ day ∧ day < 1061020391

/-- The supplement's advertised decoder bounds as a half-open interval. -/
def DayRange (day : Int) : Prop := -12699422 ≤ day ∧ day < 1061042402

instance (day : Int) : Decidable (DayRange day) :=
  inferInstanceAs (Decidable (-12699422 ≤ day ∧ day < 1061042402))

/-- Mathematical form of `to_rata_die`. The supplement uses the Unix epoch. -/
def encode (date : CivilDate) : Int :=
  let j : Int := if date.month ≤ 2 then 1 else 0
  let y := date.year + yearShift - j
  let m := (date.month : Int) + 12 * j
  let c := y / 100
  1461 * y / 4 - c + c / 4 + (979 * m - 2919) / 32 + date.day - 1 - dayShift

/-- Mathematical form of `to_date` before the 32-bit reciprocal substitution
    for division by 1461. The month and day use the supplement's EAF. -/
def decode (day : Int) : CivilDate :=
  let n₁ := 4 * (day + dayShift) + 3
  let c := n₁ / 146097
  let n₂ := 4 * (n₁ % 146097 / 4) + 3
  let z := n₂ / 1461
  let yearDay := n₂ % 1461 / 4
  let n₃ := 2141 * yearDay + 197913
  let m := n₃ / 65536
  let d := n₃ % 65536 / 2141
  let j : Int := if yearDay ≥ 306 then 1 else 0
  ⟨100 * c + z - yearShift + j, (m - 12 * j).toNat, (d + 1).toNat⟩

/-- Fixed-width `to_rata_die` with the supplement's unsigned operations
    and signed 32-bit result. -/
def encodeCpp? (date : CivilDate) : Option Int :=
  if date.Valid ∧ DateRange date then
    let j : Int := if date.month ≤ 2 then 1 else 0
    let y := unsigned 32 (date.year + yearShift - j)
    let m := unsigned 32 ((date.month : Int) + 12 * j)
    let d := unsigned 32 ((date.day : Int) - 1)
    let c := y / 100
    let yearDays := unsigned 32 (unsigned 32 (1461 * y) / 4 - c + c / 4)
    let monthDays := unsigned 32 (979 * m - 2919) / 32
    some (signed32 (yearDays + monthDays + d - dayShift))
  else none

/-- Fixed-width `to_date` with the supplement's 64-bit product, high
    and low 32-bit words and signed 32-bit year result. -/
def decodeCpp? (day : Int) : Option CivilDate :=
  if DayRange day then
    let n := unsigned 32 (day + dayShift)
    let n₁ := unsigned 32 (4 * n + 3)
    let c := n₁ / 146097
    let n₂ := unsigned 32 (4 * (n₁ % 146097 / 4) + 3)
    let p₂ := unsigned 64 (2939745 * n₂)
    let z := p₂ / 4294967296
    let yearDay := unsigned 32 p₂ / 2939745 / 4
    let n₃ := unsigned 32 (2141 * yearDay + 197913)
    let m := n₃ / 65536
    let d := n₃ % 65536 / 2141
    let j : Int := if yearDay ≥ 306 then 1 else 0
    some ⟨signed32 (100 * c + z - yearShift + j),
      (unsigned 32 (m - 12 * j)).toNat, (unsigned 32 (d + 1)).toNat⟩
  else none

end NeriSchneider

namespace LLVM

/-- Joffe's forward-year term uses the low two bits of the year. The pinned
    LLVM port instead uses signed C++ remainder. This is LLVM's packed
    month/day numerator before extracting the fields. -/
def packedMonthDay (marchYear shift yearPart : Int) : Int :=
  marchYear.tmod 4 * 512 + shift - yearPart

/-- Packed numerator with the low two bits, as in Joffe's unsigned code. -/
def packedMonthDayLowBits (marchYear shift yearPart : Int) : Int :=
  marchYear % 4 * 512 + shift - yearPart

end LLVM

/-- Signed epoch-day difference after both decoded dates pass civil validation.
    Missing or invalid dates yield no error measurement. -/
def decodedEpochDayError (left right : Option CivilDate) : Option Int := do
  let l ← left
  let r ← right
  let x ← l.toEpochDay?
  let y ← r.toEpochDay?
  return x - y

end Silmaril.Numeric.Gregorian.DateConversionReferences
