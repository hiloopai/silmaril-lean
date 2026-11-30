module

import Silmaril.Numeric.Duration.Calendar.Thms
import all Std.Time.Date.PlainDate
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.Bounded
import all Std.Time.Internal.UnitVal

namespace Silmaril.Numeric.Duration.Calendar

open Gregorian TimeZone

private def civil (year : Int) (month day : Nat) (nanos : Int := 0) : CivilReading :=
  ⟨⟨year, month, day⟩, nanos⟩

private def shift (duration : Delta) (policy : MonthEnd) (reading : CivilReading) :
    Option CivilReading := do
  let wall ← reading.toWall?
  (duration.shiftWall? policy wall).map CivilReading.ofWall

example : shift ⟨1, 0⟩ .clip (civil 2024 1 31 123) = some (civil 2024 2 29 123) := by
  decide +kernel
example : shift ⟨1, 0⟩ .reject (civil 2024 1 31) = none := by decide +kernel
example : shift ⟨1, 1⟩ .clip (civil 2023 1 31) = some (civil 2023 3 1) := by decide +kernel
example : shift ⟨-1, 0⟩ .reject (civil 0 1 31) = some (civil (-1) 12 31) := by decide +kernel
example : shift ⟨0, -1⟩ .reject (civil 1970 1 1 42) = some (civil 1969 12 31 42) := by
  decide +kernel

example : (shift ⟨1, 0⟩ .clip (civil 2024 1 31) >>= shift ⟨1, 0⟩ .clip) =
    some (civil 2024 3 29) := by decide +kernel
example : shift ⟨2, 0⟩ .clip (civil 2024 1 31) = some (civil 2024 3 31) := by decide +kernel

private def unix (seconds : Int) : UnixTime :=
  (⟨seconds⟩ : Timestamp.Ticks .utcInstant .second).denote

-- Synthetic rules. The offset advances by one hour at the first midnight
-- and returns to zero at the next midnight.
private def rules : Rules :=
  .scheduled ⟨unix (-86400), unix (3 * 86400), Offset.ofSeconds 0,
    [⟨unix 86400, Offset.ofSeconds 3600⟩, ⟨unix (2 * 86400), Offset.ofSeconds 0⟩],
    by decide +kernel⟩

private def day : Delta := ⟨0, 1⟩
private def twoDays : Delta := ⟨0, 2⟩
private def unique : Policy := ⟨.clip, .unique⟩

-- The one-day displacement from 02:00 is 23 nominal hours.
example : day.apply? rules unique (unix 7200) = some (unix (7200 + 23 * 3600)) := by decide +kernel
-- The first cut leaves 00:30 without a preimage.
example : day.apply? rules ⟨.clip, .earliest⟩ (unix 1800) = none := by decide +kernel
-- The second cut gives two preimages for the target 00:30.
example : twoDays.apply? rules unique (unix 1800) = none := by decide +kernel
example : twoDays.apply? rules ⟨.clip, .earliest⟩ (unix 1800) =
    some (unix (2 * 86400 - 1800)) := by decide +kernel
example : twoDays.apply? rules ⟨.clip, .latest⟩ (unix 1800) =
    some (unix (2 * 86400 + 1800)) := by decide +kernel
-- Anchor and target must both lie within schedule support.
example : day.apply? rules unique (unix (3 * 86400)) = none := by decide +kernel
example : day.apply? rules unique (unix (2 * 86400 + 7200)) = none := by decide +kernel

end Silmaril.Numeric.Duration.Calendar
