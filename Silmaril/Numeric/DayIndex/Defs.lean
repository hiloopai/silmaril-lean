module

/-! # A common day index for proleptic calendars

Day zero is Gregorian 1970-01-01. Consecutive integers denote consecutive
civil days. Rata Die is the same day count with Gregorian 0001-01-01 at 1.
-/

@[expose] public section

namespace Silmaril.Numeric

abbrev DayIndex := Int

namespace DayIndex

/-- Express a day index on the integer Rata Die scale. -/
def toFixedDay (day : DayIndex) : Int := day + 719163

/-- Interpret an integer Rata Die day on the common scale. -/
def ofFixedDay (fixed : Int) : DayIndex := fixed - 719163

/-- The weekday of a day index, numbered from Monday (1) to Sunday (7).
    Day zero is Thursday (4). -/
def weekday (day : DayIndex) : Int := (day + 3) % 7 + 1

end DayIndex

end Silmaril.Numeric
