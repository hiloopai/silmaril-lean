module

import Silmaril.Numeric.Calendar.TabularIslamic.Thms
meta import Silmaril.Numeric.Calendar.TabularIslamic.Defs
meta import Silmaril.Numeric.Gregorian.ISODate.Defs

open Silmaril.Numeric
open Calendar.TabularIslamic
open Calendar.TabularIslamic.CivilDate

-- Van Gent's Friday epoch. Fourmilab independently gives both Western labels.
#guard fridayEpoch = -492148
#guard DayIndex.weekday fridayEpoch = 5
#guard toEpochDay? fridayEpoch ⟨1, 1, 1⟩ = some fridayEpoch
#guard toJulian? fridayEpoch ⟨1, 1, 1⟩ = some ⟨622, 7, 16⟩
#guard ofJulian? fridayEpoch ⟨622, 7, 16⟩ = some ⟨1, 1, 1⟩
#guard toGregorian? fridayEpoch ⟨1, 1, 1⟩ = some ⟨622, 7, 19⟩
#guard ofGregorian? fridayEpoch ⟨622, 7, 19⟩ = some ⟨1, 1, 1⟩
#guard (toEpochDay? fridayEpoch ⟨1, 1, 1⟩).map Gregorian.OrdinalDate.ofEpochDay = some ⟨622, 200⟩
#guard (toEpochDay? fridayEpoch ⟨1, 1, 1⟩).map Gregorian.WeekDate.ofEpochDay = some ⟨622, 29, 5⟩
#guard (⟨622, 200⟩ : Gregorian.OrdinalDate).toEpochDay?.bind (ofEpochDay? fridayEpoch) = some ⟨1, 1, 1⟩
#guard (⟨622, 29, 5⟩ : Gregorian.WeekDate).toEpochDay?.bind (ofEpochDay? fridayEpoch) = some ⟨1, 1, 1⟩
#guard ofEpochDay? fridayEpoch (fridayEpoch - 1) = none
#guard ofJulian? fridayEpoch ⟨622, 7, 15⟩ = none
#guard ofGregorian? fridayEpoch ⟨622, 7, 18⟩ = none
#guard toJulian? (fridayEpoch - 1) ⟨1, 1, 1⟩ = some ⟨622, 7, 15⟩

-- Relative to the chosen anchor, months alternate and only the final month can grow.
#guard ofEpochDay? fridayEpoch (fridayEpoch + 29) = some ⟨1, 1, 30⟩
#guard ofEpochDay? fridayEpoch (fridayEpoch + 30) = some ⟨1, 2, 1⟩
#guard ofEpochDay? fridayEpoch (fridayEpoch + 58) = some ⟨1, 2, 29⟩
#guard ofEpochDay? fridayEpoch (fridayEpoch + 59) = some ⟨1, 3, 1⟩
#guard ofEpochDay? fridayEpoch (fridayEpoch + 353) = some ⟨1, 12, 29⟩
#guard ofEpochDay? fridayEpoch (fridayEpoch + 354) = some ⟨2, 1, 1⟩
#guard toEpochDay? fridayEpoch ⟨2, 12, 30⟩ = some (fridayEpoch + 708)
#guard ofEpochDay? fridayEpoch (fridayEpoch + 708) = some ⟨2, 12, 30⟩
#guard ofEpochDay? fridayEpoch (fridayEpoch + 709) = some ⟨3, 1, 1⟩

-- Scheme II uses year 16 where van Gent's scheme I uses year 15.
#guard ((List.range 30).map (fun n => n + 1)).filter (fun y : Nat => isLeapYear (y : Int)) =
  [2, 5, 7, 10, 13, 16, 18, 21, 24, 26, 29]
#guard toEpochDay? fridayEpoch ⟨15, 12, 30⟩ = none
#guard toEpochDay? fridayEpoch ⟨16, 12, 30⟩ = some (fridayEpoch + 5669)
#guard ofEpochDay? fridayEpoch (fridayEpoch + 10630) = some ⟨30, 12, 29⟩
#guard ofEpochDay? fridayEpoch (fridayEpoch + 10631) = some ⟨31, 1, 1⟩
#guard toEpochDay? (fridayEpoch + 1) ⟨31, 1, 1⟩ = some (fridayEpoch + 10632)

#guard toEpochDay? fridayEpoch ⟨0, 12, 30⟩ = none
#guard toEpochDay? fridayEpoch ⟨-1, 1, 1⟩ = none
#guard toEpochDay? fridayEpoch ⟨1, 0, 1⟩ = none
#guard toEpochDay? fridayEpoch ⟨1, 13, 1⟩ = none
#guard toEpochDay? fridayEpoch ⟨1, 1, 0⟩ = none
#guard toEpochDay? fridayEpoch ⟨1, 1, 31⟩ = none
#guard toEpochDay? fridayEpoch ⟨2, 2, 30⟩ = none
#guard toEpochDay? fridayEpoch ⟨1, 12, 30⟩ = none
#guard ofGregorian? fridayEpoch ⟨1900, 2, 29⟩ = none
#guard ofJulian? fridayEpoch ⟨1901, 2, 29⟩ = none
#guard (toEpochDay? fridayEpoch ⟨100000000000000000000, 1, 30⟩).bind (ofEpochDay? fridayEpoch) =
  some ⟨100000000000000000000, 1, 30⟩
