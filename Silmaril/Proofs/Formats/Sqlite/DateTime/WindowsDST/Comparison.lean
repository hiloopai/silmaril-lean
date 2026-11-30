module

public import Silmaril.Formats.Sqlite.DateTime.WindowsDST.Defs
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Numeric.TimeZone.Thms

public section

namespace Silmaril.Proofs.Formats.Sqlite.DateTime.WindowsDST

open Silmaril.Formats.Sqlite.DateTime.WindowsDST
open Silmaril.Numeric
open TimeZone (CivilReading Offset)

private theorem start_le (season : Season) (year : Int) :
    season.startSecond year ≤ (Gregorian.yearStart year + 120) * 86400 + 7 * 3600 := by
  cases season <;>
    simp only [Season.startSecond, Season.sundayOnOrAfter] <;>
    omega

private theorem stop_ge (season : Season) (year : Int) :
    (Gregorian.yearStart year + 297) * 86400 + 6 * 3600 ≤ season.stopSecond year := by
  simp only [Season.stopSecond, Season.sundayOnOrAfter]
  split <;> split <;> omega

private theorem start_lt_stop (left right : Season) (year : Int) :
    left.startSecond year < right.stopSecond year := by
  have := start_le left year
  have := stop_ge right year
  omega

theorem newYear_offsets (previous current : Season) (year : Int) (time : UnixSecond)
    (h : Gregorian.yearStart year * 86400 ≤ time.ticks ∧
      time.ticks < Gregorian.yearStart year * 86400 + 18000) :
    previous.offsetSeconds (year - 1) time = -18000 ∧
      current.offsetSeconds year time = -18000 := by
  have afterStop : previous.stopSecond (year - 1) < Gregorian.yearStart year * 86400 := by
    have shift := Gregorian.yearStart_succ (year - 1)
    rw [show year - 1 + 1 = year by omega] at shift
    have length : 365 ≤ Gregorian.daysInYear (year - 1) := by
      simp only [Gregorian.daysInYear]
      split <;> omega
    simp only [Season.stopSecond, Season.sundayOnOrAfter]
    split <;> split <;> omega
  have beforeStart : time.ticks < current.startSecond year := by
    cases current <;> simp only [Season.startSecond, Season.sundayOnOrAfter] <;> omega
  simp [Season.offsetSeconds, not_lt.mpr (afterStop.le.trans h.1), not_le.mpr beforeStart]

theorem offsetSeconds_ne_iff (left right : Season) (year : Int) (time : UnixSecond) :
    left.offsetSeconds year time ≠ right.offsetSeconds year time ↔
      left.DifferenceWindow right year time := by
  have cross₁ := start_lt_stop left right year
  have cross₂ := start_lt_stop right left year
  simp only [Season.DifferenceWindow, min_le_iff, lt_max_iff]
  by_cases hl : left.startSecond year ≤ time.ticks ∧ time.ticks < left.stopSecond year <;>
    by_cases hr : right.startSecond year ≤ time.ticks ∧ time.ticks < right.stopSecond year <;>
    simp [Season.offsetSeconds, hl, hr] <;> omega

theorem direct_year_bounds {time : UnixMillisecond} (h : Direct time) :
    1970 ≤ utcYear (querySecond time) ∧ utcYear (querySecond time) ≤ 2038 := by
  let day := (querySecond time).ticks / 86400
  have bounds : 0 ≤ day ∧ day ≤ 24854 := by
    change 0 ≤ time.ticks ∧ time.ticks ≤ 2147385600000 at h
    change 0 ≤ time.ticks / 1000 / 86400 ∧ time.ticks / 1000 / 86400 ≤ 24854
    omega
  have year := Gregorian.CivilDate.ofEpochDay_year_eq_iff.mp
    (rfl : (Gregorian.CivilDate.ofEpochDay day).year = utcYear (querySecond time))
  change Gregorian.yearStart (utcYear (querySecond time)) ≤ day ∧
    day < Gregorian.yearStart (utcYear (querySecond time) + 1) at year
  dsimp only [Gregorian.yearStart] at year
  omega

theorem localtimeDirect?_eq_iff (left right : OffsetBackend) {time : UnixMillisecond}
    (h : Direct time) :
    localtimeDirect? left time = localtimeDirect? right time ↔
      left (querySecond time) = right (querySecond time) := by
  have injective : Function.Injective (fun seconds =>
      CivilReading.ofWall ((Offset.ofSeconds seconds).toLocal time.denote)) := by
    intro a b equal
    have wall := congrArg CivilReading.toWall? equal
    simp only [CivilReading.toWall_ofWall, Option.some.injEq] at wall
    have ticks := congrArg Timestamp.Ticks.ticks wall
    change time.denote.ticks + a * 1000000000 = time.denote.ticks + b * 1000000000 at ticks
    omega
  cases hl : left (querySecond time) <;> cases hr : right (querySecond time) <;>
    simp [localtimeDirect?, h, hl, hr, injective.eq_iff]

theorem vista2007_agrees_since_1987 {time : UnixMillisecond} (h : Direct time)
    (year : 1987 ≤ utcYear (querySecond time)) :
    localtimeDirect? Profile.vista2007.backend time = localtimeDirect? Profile.newYork.backend time := by
  rw [localtimeDirect?_eq_iff _ _ h]
  by_cases extended : utcYear (querySecond time) < 2007
  · simp [Profile.backend, Profile.season, extended, Int.not_le.mpr extended, year]
  · simp [Profile.backend, Profile.season, extended, Int.not_lt.mp extended]

end Silmaril.Proofs.Formats.Sqlite.DateTime.WindowsDST
