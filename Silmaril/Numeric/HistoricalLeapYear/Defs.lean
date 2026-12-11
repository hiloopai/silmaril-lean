module

public import Silmaril.Numeric.Gregorian.Defs

/-! # Historical leap-year bugs on the Gregorian day scale

The Excel models take whole-day integer serials. The Azure model isolates
the guest agent's certificate expiry date calculation.
See `docs/projects/numerics/historical-leap-year.md` for the source pins and profiles.
-/

@[expose] public section

namespace Silmaril.Numeric.HistoricalLeapYear

open Gregorian (CivilDate)

namespace Excel

/-- Gregorian epoch day of 9999-12-31, the last date in either system. -/
def lastDay : Int := 2932896

namespace Date1900

/-- Gregorian epoch day of 1900-01-01, represented by serial 1. -/
def firstDay : Int := -25567

/-- Gregorian epoch day of 1900-03-01, the first real day after the phantom. -/
def marchStart : Int := -25508

/-- Whole-day serial of 9999-12-31 in the 1900 system. -/
def lastSerial : Int := 2958465

/-- Real days occupy 1–59 and 61 through `lastSerial`. Serial 0 has no civil
    date in this profile. Serial 60 has a label but no Gregorian epoch day. -/
def toEpochDay? (serial : Int) : Option Int :=
  if 1 ≤ serial ∧ serial ≤ lastSerial ∧ serial ≠ 60 then
    some (firstDay + serial - (if serial < 60 then 1 else 2))
  else none

/-- Encode a Gregorian day in the date range, skipping serial 60. -/
def ofEpochDay? (day : Int) : Option Int :=
  if firstDay ≤ day ∧ day ≤ lastDay then
    some (day - firstDay + (if day < marchStart then 1 else 2))
  else none

def toCivil? (serial : Int) : Option CivilDate :=
  (toEpochDay? serial).map CivilDate.ofEpochDay

def ofCivil? (date : CivilDate) : Option Int :=
  date.toEpochDay?.bind ofEpochDay?

/-- A real date or the spreadsheet label 1900-02-29. -/
inductive Label where
  | date (value : CivilDate)
  | fictitiousLeapDay
  deriving DecidableEq, Repr

/-- Decode the displayed date label, preserving the phantom at 60. -/
def toLabel? (serial : Int) : Option Label :=
  if serial = 60 then some .fictitiousLeapDay else (toCivil? serial).map Label.date

end Date1900

namespace Date1904

/-- Gregorian epoch day of 1904-01-01, represented by serial 0. -/
def firstDay : Int := -24107

/-- Whole-day serial of 9999-12-31 in the 1904 system. -/
def lastSerial : Int := 2957003

/-- Real days occupy 0 through `lastSerial`, with no extra leap-day label. -/
def toEpochDay? (serial : Int) : Option Int :=
  if 0 ≤ serial ∧ serial ≤ lastSerial then some (firstDay + serial) else none

def ofEpochDay? (day : Int) : Option Int :=
  if firstDay ≤ day ∧ day ≤ lastDay then some (day - firstDay) else none

def toCivil? (serial : Int) : Option CivilDate :=
  (toEpochDay? serial).map CivilDate.ofEpochDay

def ofCivil? (date : CivilDate) : Option Int :=
  date.toEpochDay?.bind ofEpochDay?

end Date1904

/-- Convert through the real day, requiring it to be supported by both systems. -/
def to1904? (serial1900 : Int) : Option Int :=
  (Date1900.toEpochDay? serial1900).bind Date1904.ofEpochDay?

/-- Convert through the real day, requiring it to be supported by both systems. -/
def to1900? (serial1904 : Int) : Option Int :=
  (Date1904.toEpochDay? serial1904).bind Date1900.ofEpochDay?

end Excel

namespace Azure2012

/-- The guest agent incremented the year field and retained the month and day.
    The resulting fields can be invalid, as on 2012-02-29. -/
def expiryCandidate (date : CivilDate) : CivilDate :=
  ⟨date.year + 1, date.month, date.day⟩

/-- Observe the expiry as a Gregorian day. Require a valid input in years
    1–9998 so the incremented year is in 2–9999. Invalid expiry fields yield
    no chronological result. -/
def expiryEpochDay? (date : CivilDate) : Option Int :=
  if 1 ≤ date.year ∧ date.year ≤ 9998 ∧ date.Valid then
    (expiryCandidate date).toEpochDay?
  else none

end Azure2012

end Silmaril.Numeric.HistoricalLeapYear
