module

public import Silmaril.Numeric.TimeZone.Defs

/-! # Eastern US offset profiles for SQLite's direct local-time branch

These profiles describe offset backends on nominal Gregorian time. See
`docs/projects/databases/sqlite-windows-dst.md` for the Windows configuration assumptions,
historical reference coverage and SQLite source pin.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.DateTime.WindowsDST

open Silmaril.Numeric
open TimeZone (CivilReading Offset)

abbrev UnixSecond := Timestamp.Ticks .utcInstant .second
abbrev UnixMillisecond := Timestamp.Ticks .utcInstant .millisecond

/-- The start and end policies needed for the New York reference and the two
    Windows profiles. All transitions occur at 02:00 on the pre-change wall clock. -/
inductive Season where
  | lastApril
  | firstApril
  | extended
  | emergency1974
  | emergency1975
  deriving DecidableEq, Repr

namespace Season

/-- Epoch day zero was a Thursday, four days after Sunday. -/
def sundayOnOrAfter (day : Int) : Int := day + (-(day + 4)) % 7

/-- The nominal UTC second at which daylight time starts in New York.
    The Sunday anchors are April 24, April 1 and March 8 respectively.
    The emergency starts are January 6, 1974 and February 23, 1975. -/
def startSecond (season : Season) (year : Int) : Int :=
  let jan := Gregorian.yearStart year
  let leapDay : Int := if Gregorian.isLeapYear year then 1 else 0
  let day := match season with
    | .lastApril => sundayOnOrAfter (jan + 113 + leapDay)
    | .firstApril => sundayOnOrAfter (jan + 90 + leapDay)
    | .extended => sundayOnOrAfter (jan + 66 + leapDay)
    | .emergency1974 => jan + 5
    | .emergency1975 => jan + 53 + leapDay
  day * 86400 + 7 * 3600

/-- The nominal UTC second at which standard time resumes in New York.
    The Sunday anchors are November 1 and October 25. -/
def stopSecond (season : Season) (year : Int) : Int :=
  let jan := Gregorian.yearStart year
  let leapDay : Int := if Gregorian.isLeapYear year then 1 else 0
  let anchor := if season = .extended then 304 else 297
  sundayOnOrAfter (jan + anchor + leapDay) * 86400 + 6 * 3600

/-- Intervals include the start and exclude the stop. The standard offset is
    −05:00 and the one-hour daylight advance gives −04:00. -/
def offsetSeconds (season : Season) (year : Int) (time : UnixSecond) : Int :=
  if season.startSecond year ≤ time.ticks ∧ time.ticks < season.stopSecond year then
    -14400
  else -18000

end Season

inductive Profile where
  /-- The `America/New_York` reference over SQLite's direct range. -/
  | newYork
  /-- An updated backend that applies the single post-2007 rule to every query. -/
  | updatedSingleRule
  /-- Eastern Standard Time with the 2006 and 2007 registry records, assuming
      the backend reuses the nearer endpoint record outside the table. -/
  | vista2007
  deriving DecidableEq, Repr

/-- Select a recurrence for the supplied year. The Vista profile clamps the
    record selection and instantiates that recurrence in the requested year. -/
def Profile.season (profile : Profile) (year : Int) : Season :=
  match profile with
  | .newYork =>
    if 2007 ≤ year then .extended
    else if 1987 ≤ year then .firstApril
    else if year = 1974 then .emergency1974
    else if year = 1975 then .emergency1975
    else .lastApril
  | .updatedSingleRule => .extended
  | .vista2007 => if year < 2007 then .firstApril else .extended

/-- The Gregorian year on the nominal UTC coordinate. Each modeled transition
    stays within the same local and UTC year. -/
def utcYear (time : UnixSecond) : Int :=
  (Gregorian.CivilDate.ofEpochDay (time.ticks / 86400)).year

/-- A successful C-runtime call is represented by its signed additive offset
    in whole seconds. Failure yields `none`. -/
abbrev OffsetBackend := UnixSecond → Option Int

def Profile.backend (profile : Profile) : OffsetBackend := fun time =>
  let year := utcYear time
  some ((profile.season year).offsetSeconds year time)

/-- The exact inclusive upper bound of the direct branch in SQLite 3.54.1,
    2038-01-18 00:00:00 UTC in Unix milliseconds. -/
def directLastMillisecond : Int := 2147385600000

/-- The source guard after subtracting the Unix epoch from Julian milliseconds. -/
def Direct (time : UnixMillisecond) : Prop :=
  0 ≤ time.ticks ∧ time.ticks ≤ directLastMillisecond

instance (time : UnixMillisecond) : Decidable (Direct time) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The backend sees only the whole Unix second. -/
def querySecond (time : UnixMillisecond) : UnixSecond := ⟨time.ticks / 1000⟩

/-- Forward UTC to local civil conversion on the direct branch. Applying the
    returned offset to the original millisecond coordinate retains the remainder.
    Outside the direct branch or on backend failure the result is `none`. -/
def localtimeDirect? (backend : OffsetBackend) (time : UnixMillisecond) : Option CivilReading :=
  if Direct time then
    (backend (querySecond time)).map fun seconds =>
      CivilReading.ofWall ((Offset.ofSeconds seconds).toLocal time.denote)
  else none

/-- Where two recurrences choose opposite offsets. Each half-open interval is
    bounded by the two spring cuts or the two autumn cuts. Equal cuts give an
    empty interval. -/
def Season.DifferenceWindow (left right : Season) (year : Int) (time : UnixSecond) : Prop :=
  (min (left.startSecond year) (right.startSecond year) ≤ time.ticks ∧
    time.ticks < max (left.startSecond year) (right.startSecond year)) ∨
  (min (left.stopSecond year) (right.stopSecond year) ≤ time.ticks ∧
    time.ticks < max (left.stopSecond year) (right.stopSecond year))

end Silmaril.Formats.Sqlite.DateTime.WindowsDST
