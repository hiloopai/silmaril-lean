module

import Silmaril.Formats.Sqlite.DateTime.WindowsDST.Thms
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

namespace Silmaril.Formats.Sqlite.DateTime.WindowsDST

open Silmaril.Numeric.Gregorian (CivilDate)
open Silmaril.Numeric.TimeZone (CivilReading)

private def atUtc (date : CivilDate) (secondOfDay : Int) (millisecond : Int := 0) :
    Option UnixMillisecond :=
  date.toEpochDay?.map fun day => ⟨(day * 86400 + secondOfDay) * 1000 + millisecond⟩

private def wall (date : CivilDate) (secondOfDay : Int) (millisecond : Int := 0) : CivilReading :=
  ⟨date, secondOfDay * 1000000000 + millisecond * 1000000⟩

private def readings (date : CivilDate) (secondOfDay : Int) (millisecond : Int := 0) :
    Option (CivilReading × CivilReading × CivilReading) := do
  let time ← atUtc date secondOfDay millisecond
  let reference ← localtimeDirect? Profile.newYork.backend time
  let single ← localtimeDirect? Profile.updatedSingleRule.backend time
  let vista ← localtimeDirect? Profile.vista2007.backend time
  pure (reference, single, vista)

-- 2006 spring: the single-rule clock jumps on March 12. The reference and
-- Vista profile jump on April 2. Each row gives reference, single rule, Vista.
example : readings ⟨2006, 3, 12⟩ (7 * 3600 - 1) 999 =
    some (wall ⟨2006, 3, 12⟩ 7199 999, wall ⟨2006, 3, 12⟩ 7199 999,
      wall ⟨2006, 3, 12⟩ 7199 999) := by decide +kernel
example : readings ⟨2006, 3, 12⟩ (7 * 3600) =
    some (wall ⟨2006, 3, 12⟩ 7200, wall ⟨2006, 3, 12⟩ 10800,
      wall ⟨2006, 3, 12⟩ 7200) := by decide +kernel
example : readings ⟨2006, 4, 2⟩ (7 * 3600 - 1) 999 =
    some (wall ⟨2006, 4, 2⟩ 7199 999, wall ⟨2006, 4, 2⟩ 10799 999,
      wall ⟨2006, 4, 2⟩ 7199 999) := by decide +kernel
example : readings ⟨2006, 4, 2⟩ (7 * 3600) =
    some (wall ⟨2006, 4, 2⟩ 10800, wall ⟨2006, 4, 2⟩ 10800,
      wall ⟨2006, 4, 2⟩ 10800) := by decide +kernel

-- 2006 autumn: the reference and Vista roll back on October 29. The single
-- rule rolls back on November 5. Rollback is at 06:00 UTC (02:00 daylight time).
example : readings ⟨2006, 10, 29⟩ (6 * 3600 - 1) 999 =
    some (wall ⟨2006, 10, 29⟩ 7199 999, wall ⟨2006, 10, 29⟩ 7199 999,
      wall ⟨2006, 10, 29⟩ 7199 999) := by decide +kernel
example : readings ⟨2006, 10, 29⟩ (6 * 3600) =
    some (wall ⟨2006, 10, 29⟩ 3600, wall ⟨2006, 10, 29⟩ 7200,
      wall ⟨2006, 10, 29⟩ 3600) := by decide +kernel
example : readings ⟨2006, 11, 5⟩ (6 * 3600 - 1) 999 =
    some (wall ⟨2006, 11, 5⟩ 3599 999, wall ⟨2006, 11, 5⟩ 7199 999,
      wall ⟨2006, 11, 5⟩ 3599 999) := by decide +kernel
example : readings ⟨2006, 11, 5⟩ (6 * 3600) =
    some (wall ⟨2006, 11, 5⟩ 3600, wall ⟨2006, 11, 5⟩ 3600,
      wall ⟨2006, 11, 5⟩ 3600) := by decide +kernel

-- Enactment (2005-08-08), the still-unchanged 2005 autumn, statutory effect
-- (2007-03-01), then both transitions of the first season under the new law.
example : readings ⟨2005, 8, 8⟩ (16 * 3600) =
    some (wall ⟨2005, 8, 8⟩ 43200, wall ⟨2005, 8, 8⟩ 43200,
      wall ⟨2005, 8, 8⟩ 43200) := by decide +kernel
example : readings ⟨2005, 11, 1⟩ (16 * 3600) =
    some (wall ⟨2005, 11, 1⟩ 39600, wall ⟨2005, 11, 1⟩ 43200,
      wall ⟨2005, 11, 1⟩ 39600) := by decide +kernel
example : readings ⟨2007, 3, 1⟩ (17 * 3600) =
    some (wall ⟨2007, 3, 1⟩ 43200, wall ⟨2007, 3, 1⟩ 43200,
      wall ⟨2007, 3, 1⟩ 43200) := by decide +kernel
example : readings ⟨2007, 3, 11⟩ (7 * 3600 - 1) 999 =
    some (wall ⟨2007, 3, 11⟩ 7199 999, wall ⟨2007, 3, 11⟩ 7199 999,
      wall ⟨2007, 3, 11⟩ 7199 999) := by decide +kernel
example : readings ⟨2007, 3, 11⟩ (7 * 3600) =
    some (wall ⟨2007, 3, 11⟩ 10800, wall ⟨2007, 3, 11⟩ 10800,
      wall ⟨2007, 3, 11⟩ 10800) := by decide +kernel
example : readings ⟨2007, 11, 4⟩ (6 * 3600 - 1) 999 =
    some (wall ⟨2007, 11, 4⟩ 7199 999, wall ⟨2007, 11, 4⟩ 7199 999,
      wall ⟨2007, 11, 4⟩ 7199 999) := by decide +kernel
example : readings ⟨2007, 11, 4⟩ (6 * 3600) =
    some (wall ⟨2007, 11, 4⟩ 3600, wall ⟨2007, 11, 4⟩ 3600,
      wall ⟨2007, 11, 4⟩ 3600) := by decide +kernel

-- The amendment passed in 1986. The first April start it changed was in 1987.
example : readings ⟨1986, 4, 6⟩ (7 * 3600) =
    some (wall ⟨1986, 4, 6⟩ 7200, wall ⟨1986, 4, 6⟩ 10800,
      wall ⟨1986, 4, 6⟩ 10800) := by decide +kernel
example : readings ⟨1986, 4, 27⟩ (7 * 3600) =
    some (wall ⟨1986, 4, 27⟩ 10800, wall ⟨1986, 4, 27⟩ 10800,
      wall ⟨1986, 4, 27⟩ 10800) := by decide +kernel
example : readings ⟨1987, 4, 5⟩ (7 * 3600) =
    some (wall ⟨1987, 4, 5⟩ 10800, wall ⟨1987, 4, 5⟩ 10800,
      wall ⟨1987, 4, 5⟩ 10800) := by decide +kernel

-- The 1974 and 1975 emergency spring transitions reverse which clock is ahead.
example : readings ⟨1974, 1, 6⟩ (7 * 3600) =
    some (wall ⟨1974, 1, 6⟩ 10800, wall ⟨1974, 1, 6⟩ 7200,
      wall ⟨1974, 1, 6⟩ 7200) := by decide +kernel
example : readings ⟨1975, 2, 23⟩ (7 * 3600) =
    some (wall ⟨1975, 2, 23⟩ 10800, wall ⟨1975, 2, 23⟩ 7200,
      wall ⟨1975, 2, 23⟩ 7200) := by decide +kernel

-- Direct branch endpoints, adjacent mapped inputs, and an admitted backend failure.
example : atUtc ⟨2038, 1, 18⟩ 0 = some ⟨directLastMillisecond⟩ := by decide +kernel
example : readings ⟨1970, 1, 1⟩ 0 =
    some (wall ⟨1969, 12, 31⟩ 68400, wall ⟨1969, 12, 31⟩ 68400,
      wall ⟨1969, 12, 31⟩ 68400) := by decide +kernel
example : readings ⟨2038, 1, 18⟩ 0 =
    some (wall ⟨2038, 1, 17⟩ 68400, wall ⟨2038, 1, 17⟩ 68400,
      wall ⟨2038, 1, 17⟩ 68400) := by decide +kernel
example : readings ⟨1969, 12, 31⟩ 86399 999 = none := by decide +kernel
example : readings ⟨2038, 1, 18⟩ 0 1 = none := by decide +kernel
example : localtimeDirect? (fun _ => none) ⟨0⟩ = none := by decide +kernel

end Silmaril.Formats.Sqlite.DateTime.WindowsDST
