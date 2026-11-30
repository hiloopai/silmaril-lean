module

public import Silmaril.Numeric.Julian.Defs

/-! # Tabular Islamic dates, van Gent scheme II

Labels use AH years starting at 1, with one-based months and days. The epoch
is a separate `DayIndex` input. `fridayEpoch` selects the civil Friday anchor.
Conversion assigns labels to whole day indices, without an observer or time of day.
-/

@[expose] public section

namespace Silmaril.Numeric.Calendar.TabularIslamic

/-- The day index of 1 Muḥarram 1 AH in the Friday profile. This is
    Julian 622-07-16 and proleptic Gregorian 0622-07-19. -/
def fridayEpoch : DayIndex := DayIndex.ofFixedDay 227015

/-- Scheme II inserts an extra day in years 2, 5, 7, 10, 13, 16, 18, 21,
    24, 26 and 29 of each 30-year cycle. -/
def isLeapYear (year : Int) : Bool := decide ((11 * year + 14) % 30 < 11)

def daysInYear (year : Int) : Nat := if isLeapYear year then 355 else 354

/-- Odd months have 30 days. Even months have 29, except month 12 in a leap
    year. Out-of-range months have length zero. -/
def daysInMonth (year : Int) (month : Nat) : Nat :=
  if 1 ≤ month ∧ month ≤ 12 then
    if month % 2 = 1 ∨ (month = 12 ∧ isLeapYear year = true) then 30 else 29
  else 0

/-- The first day of an AH year. With `year - 1` completed years, the cycle
    contributes 354 days per year and `(11 * (year - 1) + 14) / 30` leap days. -/
def yearStart (epoch year : Int) : Int :=
  epoch + (10631 * (year - 1) + 14) / 30

/-- A tabular Islamic date candidate. Valid years are all integers at least 1. -/
@[ext] structure CivilDate where
  year : Int
  month : Nat
  day : Nat
  deriving DecidableEq, Repr

namespace Internal

/-- Invert the scheme II year starts for a day offset from the AH epoch. -/
def yearOfOffset (offset : Int) : Int := (30 * offset + 15) / 10631 + 1

/-- Offset of a one-based month start. Each complete pair contributes 59 days. -/
def monthStart (month : Int) : Int := (59 * (month - 1) + 1) / 2

/-- Invert the month starts. The final leap day still belongs to month 12. -/
def monthOfOffset (offset : Int) : Nat := (min 12 (2 * offset / 59 + 1)).toNat

end Internal

namespace CivilDate

/-- AH year, month and day bounds for scheme II. -/
def Valid (date : CivilDate) : Prop :=
  1 ≤ date.year ∧ 1 ≤ date.month ∧ date.month ≤ 12 ∧
    1 ≤ date.day ∧ date.day ≤ daysInMonth date.year date.month

instance (date : CivilDate) : Decidable date.Valid :=
  inferInstanceAs (Decidable (1 ≤ date.year ∧ 1 ≤ date.month ∧ date.month ≤ 12 ∧
    1 ≤ date.day ∧ date.day ≤ daysInMonth date.year date.month))

open Internal

/-- Encode a valid AH date on the shared day index. -/
def toEpochDay? (epoch : DayIndex) (date : CivilDate) : Option DayIndex :=
  if date.Valid then some (yearStart epoch date.year + monthStart date.month + date.day - 1 : Int)
  else none

/-- Decode any day on or after the chosen epoch. The quotient inverts
    `yearStart`, then the within-year offset determines the month and day. -/
def ofEpochDay? (epoch day : DayIndex) : Option CivilDate :=
  if day < epoch then none else
    let year := yearOfOffset (day - epoch)
    let offset := day - yearStart epoch year
    let month := monthOfOffset offset
    some ⟨year, month, (offset - monthStart month + 1).toNat⟩

/-- Relabel a valid AH date as a proleptic Gregorian calendar date. -/
def toGregorian? (epoch : DayIndex) (date : CivilDate) : Option Gregorian.CivilDate :=
  (date.toEpochDay? epoch).map Gregorian.CivilDate.ofEpochDay

/-- Decode a valid Gregorian label on or after the AH epoch. -/
def ofGregorian? (epoch : DayIndex) (date : Gregorian.CivilDate) : Option CivilDate :=
  date.toEpochDay?.bind (ofEpochDay? epoch)

/-- Relabel a valid AH date as a proleptic Julian calendar date. -/
def toJulian? (epoch : DayIndex) (date : CivilDate) : Option Julian.CivilDate :=
  (date.toEpochDay? epoch).map Julian.CivilDate.ofEpochDay

/-- Decode a valid Julian label on or after the AH epoch. -/
def ofJulian? (epoch : DayIndex) (date : Julian.CivilDate) : Option CivilDate :=
  date.toEpochDay?.bind (ofEpochDay? epoch)

end CivilDate

end Silmaril.Numeric.Calendar.TabularIslamic
