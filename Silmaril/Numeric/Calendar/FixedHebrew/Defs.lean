module

public import Silmaril.Numeric.DayIndex.Defs
public import Silmaril.Numeric.Gregorian.ISODate.Defs

/-! # Fixed Hebrew civil dates

The arithmetic profile assigns whole civil day labels to AM years 1 and later.
Months are numbered from Nisan (1), while the AM year starts at Tishri (7).
The epoch supplies the day index of 1 Tishri AM 1. See
`docs/projects/numerics/fixed-hebrew-calendar.md` for the rule and epoch sources.
-/

@[expose] public section

namespace Silmaril.Numeric.Calendar.FixedHebrew

/-- The conventional day of 1 Tishri AM 1, Julian 3761 BCE October 7
    (proleptic Gregorian astronomical year −3760, September 7). -/
def amEpoch : DayIndex := DayIndex.ofFixedDay (-1373427)

/-- Leap years are years 3, 6, 8, 11, 14, 17 and 19 of the 19-year cycle. -/
def isLeapYear (year : Int) : Bool := decide ((7 * year + 1) % 19 < 7)

namespace Internal

/-- The number of month steps from the arithmetic molad of Tishri AM 1. -/
def monthsBefore (year : Int) : Int := (235 * (year - 1) + 1) / 19

/-- The conventional molad count, in parts (1/1080 hour) from the start of
    the AM 1 molad day. The origin molad is at 5 hours and 204 parts and
    a mean month is 29 days, 12 hours and 793 parts. -/
def moladParts (year : Int) : Int := 5604 + 765433 * monthsBefore year

/-- The four postponement rules. On the molad day, apply Molad Zaken,
    GaTRaD or BeTuTaKPaT. Then apply Lo ADU Rosh to the resulting day.
    Weekday 0 is Monday, with 25920 parts per day. -/
def postponement (previousLeap leap : Bool) (weekday parts : Int) : Int :=
  let delay :=
    if 19440 ≤ parts ∨ (weekday = 1 ∧ 9924 ≤ parts ∧ leap = false) ∨
        (weekday = 0 ∧ 16789 ≤ parts ∧ previousLeap = true)
    then 1 else 0
  let candidate := (weekday + delay) % 7
  if candidate = 6 ∨ candidate = 2 ∨ candidate = 4 then delay + 1 else delay

def startOffset (year : Int) : Int :=
  let parts := moladParts year
  let day := parts / 25920
  day + postponement (isLeapYear (year - 1)) (isLeapYear year) (day % 7) (parts % 25920)

end Internal

/-- The shared day index of 1 Tishri of an AM year. The epoch translates
    the results without changing the conventional postponement weekdays. -/
def yearStart (epoch : DayIndex) (year : Int) : DayIndex :=
  epoch + Internal.startOffset year

/-- The number of days between this and the following Tishri start. -/
def daysInYear (year : Int) : Int := Internal.startOffset (year + 1) - Internal.startOffset year

/-- Length of a Nisan-numbered month. Month 12 is Adar in a common year
    and Adar I in a leap year. Month 13 (Adar II) exists only in leap years.
    An absent or out-of-range month has length zero. -/
def daysInMonth (year : Int) (month : Nat) : Nat :=
  match month with
  | 1 | 3 | 5 | 7 | 11 => 30
  | 2 | 4 | 6 | 10 => 29
  | 8 => if daysInYear year % 10 = 5 then 30 else 29
  | 9 => if daysInYear year % 10 = 3 then 29 else 30
  | 12 => if isLeapYear year then 30 else 29
  | 13 => if isLeapYear year then 29 else 0
  | _ => 0

namespace Internal

/-- Zero-based position in Tishri-first order. The Adar II slot stays in
    the order with length zero in a common year. -/
def monthIndex (month : Nat) : Nat := if 7 ≤ month then month - 7 else month + 6

/-- The month number at a Tishri-first position in 0 through 12. -/
def monthAt (index : Nat) : Nat := if index < 7 then index + 7 else index - 6

/-- The offset of a Tishri-first position, summing the preceding slots. -/
def monthStart (year : Int) : Nat → Nat
  | 0 => 0
  | i + 1 => monthStart year i + daysInMonth year (monthAt i)

end Internal

/-- A date candidate with an AM year and one-based month and day. -/
@[ext] structure CivilDate where
  year : Int
  month : Nat
  day : Nat
  deriving DecidableEq, Repr

namespace CivilDate

/-- A positive AM year and a one-based day within a present month. -/
def Valid (date : CivilDate) : Prop :=
  1 ≤ date.year ∧ 1 ≤ date.month ∧ date.month ≤ 13 ∧
    1 ≤ date.day ∧ date.day ≤ daysInMonth date.year date.month

instance (date : CivilDate) : Decidable date.Valid :=
  inferInstanceAs (Decidable (1 ≤ date.year ∧ 1 ≤ date.month ∧ date.month ≤ 13 ∧
    1 ≤ date.day ∧ date.day ≤ daysInMonth date.year date.month))

/-- Encode a valid AM date on the shared day index. -/
def toEpochDay? (epoch : DayIndex) (date : CivilDate) : Option DayIndex :=
  if date.Valid then
    some (yearStart epoch date.year + Internal.monthStart date.year (Internal.monthIndex date.month)
      + date.day - 1 : Int)
  else none

/-- The reverse relation specifies which AM label denotes a given day. -/
def Represents (epoch : DayIndex) (date : CivilDate) (day : DayIndex) : Prop :=
  date.toEpochDay? epoch = some day

/-- Relabel a valid AM date through the shared day index. -/
def toGregorian? (epoch : DayIndex) (date : CivilDate) : Option Gregorian.CivilDate :=
  (date.toEpochDay? epoch).map Gregorian.CivilDate.ofEpochDay

/-- Relabel a valid AM date as a Gregorian ordinal date. -/
def toOrdinal? (epoch : DayIndex) (date : CivilDate) : Option Gregorian.OrdinalDate :=
  (date.toEpochDay? epoch).map Gregorian.OrdinalDate.ofEpochDay

/-- Relabel a valid AM date as an ISO week date. -/
def toWeek? (epoch : DayIndex) (date : CivilDate) : Option Gregorian.WeekDate :=
  (date.toEpochDay? epoch).map Gregorian.WeekDate.ofEpochDay

end CivilDate

end Silmaril.Numeric.Calendar.FixedHebrew
