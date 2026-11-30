module

public import Silmaril.Numeric.DayIndex.Defs
public import Silmaril.Numeric.Gregorian.Defs

/-! # Proleptic Julian civil dates

Years are unbounded integers in astronomical numbering. Year 0 is 1 BCE.
Month and day fields are one-based. Julian 0001-01-01 is fixed day −1,
two days before Gregorian 0001-01-01. The calendar applies in every year.
-/

@[expose] public section

namespace Silmaril.Numeric.Julian

/-- Every fourth astronomical year is a leap year. -/
def isLeapYear (year : Int) : Bool := year % 4 == 0

def daysInYear (year : Int) : Nat := if isLeapYear year then 366 else 365

/-- January 1 on the shared day index, counting previous leap years with floor division. -/
def yearStart (year : Int) : DayIndex :=
  let previous := year - 1
  DayIndex.ofFixedDay (-1) + 365 * previous + previous / 4

/-- A Julian civil date candidate. -/
@[ext] structure CivilDate where
  year : Int
  month : Nat
  day : Nat
  deriving DecidableEq, Repr

namespace Internal

/-- Use Gregorian year 4 or 1 for the shared month layout within a leap or common year. -/
def shapeYear (year : Int) : Int := if isLeapYear year then 4 else 1

def shapeDate (date : CivilDate) : Gregorian.CivilDate :=
  ⟨shapeYear date.year, date.month, date.day⟩

end Internal

/-- The length of a one-based month, or zero outside 1–12. -/
def daysInMonth (year : Int) (month : Nat) : Nat :=
  Gregorian.daysInMonth (Internal.shapeYear year) month

namespace CivilDate

/-- The month is in 1–12 and the day is in 1 through the length of that month. -/
def Valid (date : CivilDate) : Prop :=
  1 ≤ date.month ∧ date.month ≤ 12 ∧ 1 ≤ date.day ∧
    date.day ≤ daysInMonth date.year date.month

instance (date : CivilDate) : Decidable date.Valid :=
  inferInstanceAs (Decidable (1 ≤ date.month ∧ date.month ≤ 12 ∧ 1 ≤ date.day ∧
    date.day ≤ daysInMonth date.year date.month))

/-- Return the common day index of a valid Julian label. -/
def toEpochDay? (date : CivilDate) : Option DayIndex :=
  let shape := Internal.shapeDate date
  shape.toEpochDay?.map fun day => day - Gregorian.yearStart shape.year + yearStart date.year

/-- Recover a Julian label from any signed day. Find the Julian year by floor
    division in the 1461-day cycle, then decode its day of year with the
    corresponding month layout. -/
def ofEpochDay (day : DayIndex) : CivilDate :=
  let year := (4 * (day - yearStart 1) + 1464) / 1461
  let shape := Internal.shapeYear year
  let date := Gregorian.CivilDate.ofEpochDay (day - yearStart year + Gregorian.yearStart shape)
  ⟨year, date.month, date.day⟩

/-- Relabel a valid Julian date in the proleptic Gregorian calendar. -/
def toGregorian? (date : CivilDate) : Option Gregorian.CivilDate :=
  date.toEpochDay?.map Gregorian.CivilDate.ofEpochDay

/-- Relabel a valid Gregorian date in the proleptic Julian calendar. -/
def ofGregorian? (date : Gregorian.CivilDate) : Option CivilDate :=
  date.toEpochDay?.map ofEpochDay

end CivilDate

end Silmaril.Numeric.Julian
