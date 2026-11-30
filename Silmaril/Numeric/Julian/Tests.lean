module

import Silmaril.Numeric.Julian.Thms
meta import Silmaril.Numeric.Julian.Defs

open Silmaril.Numeric
open Julian (CivilDate)
open Julian.CivilDate (ofEpochDay ofGregorian?)

-- The same index carries both labels. Rata Die 1 was a Monday.
#guard DayIndex.toFixedDay 0 = 719163
#guard ((⟨1, 1, 1⟩ : Gregorian.CivilDate).toEpochDay?).map DayIndex.toFixedDay = some 1
#guard DayIndex.weekday (DayIndex.ofFixedDay 1) = 1
#guard DayIndex.weekday (-4) = 7
#guard DayIndex.weekday 0 = 4
#guard ofEpochDay 0 = ⟨1969, 12, 19⟩
#guard ofGregorian? ⟨1970, 1, 1⟩ = some ⟨1969, 12, 19⟩
#guard (⟨1, 1, 1⟩ : CivilDate).toEpochDay? = some (-719164)
#guard ofEpochDay (-719162) = ⟨1, 1, 3⟩

-- Astronomical year zero is leap. Negative cycles extend across the epoch.
#guard ofEpochDay (-719531) = ⟨-1, 12, 31⟩
#guard ofEpochDay (-719530) = ⟨0, 1, 1⟩
#guard (⟨0, 2, 29⟩ : CivilDate).toEpochDay? = some (-719471)
#guard ofEpochDay (-719470) = ⟨0, 3, 1⟩
#guard (⟨-4, 2, 29⟩ : CivilDate).toEpochDay? = some (-720932)

-- Both calendars stay proleptic through the October 1582 cutover dates.
#guard (⟨1582, 10, 4⟩ : CivilDate).toGregorian? = some ⟨1582, 10, 14⟩
#guard (⟨1582, 10, 5⟩ : CivilDate).toEpochDay? = some (-141427)
#guard ofGregorian? ⟨1582, 10, 15⟩ = some ⟨1582, 10, 5⟩

-- A Julian leap century is a Gregorian common century.
#guard (⟨1900, 2, 29⟩ : CivilDate).toGregorian? = some ⟨1900, 3, 13⟩
#guard ofEpochDay (-25495) = ⟨1900, 3, 1⟩
#guard ofGregorian? ⟨1900, 2, 29⟩ = none
#guard (⟨1901, 2, 29⟩ : CivilDate).toEpochDay? = none
#guard (⟨1900, 4, 31⟩ : CivilDate).toEpochDay? = none
#guard (⟨1900, 0, 1⟩ : CivilDate).toEpochDay? = none
#guard (⟨1900, 13, 1⟩ : CivilDate).toEpochDay? = none
#guard (⟨1900, 1, 0⟩ : CivilDate).toEpochDay? = none

#guard (⟨-28, 2, 29⟩ : CivilDate).toEpochDay? = some (-729698)
#guard (⟨-28, 2, 29⟩ : CivilDate).toEpochDay?.map DayIndex.weekday =
  (⟨0, 2, 29⟩ : CivilDate).toEpochDay?.map DayIndex.weekday

#guard (ofEpochDay (-100000000000000000000)).toEpochDay? = some (-100000000000000000000)
#guard (ofEpochDay 100000000000000000000).toEpochDay? = some 100000000000000000000
