module

public import Silmaril.Numeric.DayIndex.Defs
public import Silmaril.Numeric.Gregorian.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

/-! # Two January solar tables

These schemas cover selected columns of the 1767 British almanac, January p. 2,
and the 1912 American ephemeris, January p. 3 (table II). Both use Greenwich
and a noon-based astronomical day. The first uses apparent solar noon and the
second uses mean solar noon. See `docs/projects/numerics/astronomy-source-coverage.md`
for the edition, scan and instruction-page pins.

The day-index projection checks the literal Gregorian fields and the printed
weekday. It identifies the civil date carrying the same label as the
astronomical noon. It leaves the meridian, hour origin and apparent or mean
solar time as source conventions. The 1912 page also prints a January day 32,
which is retained as a table label and has no literal Gregorian projection.

The solar coordinates are equatorial angles. The 1912 instructions explicitly
include aberration and nutation. The precise 1767 reduction and equinox, a
modern frame mapping for either table, and a conversion to a uniform time scale
would need separate evidence. The schemas supply no Cartesian state, distance
or physical clock.
-/

@[expose] public section

namespace Silmaril.Science.Astronomy.Ephemeris.Tables

open Silmaril.Numeric

/-- Greenwich table arguments at zero hours of the named astronomical day. -/
inductive GreenwichNoon where
  | apparentSolar
  | meanSolar
  deriving DecidableEq

/-- The position conventions distinguished by the two source pages. -/
inductive SolarPlace where
  /-- Printed equatorial coordinates with no reduction model in this profile. -/
  | tabulatedEquatorial
  /-- Apparent RA and Dec with aberration and nutation per the 1912 instructions. -/
  | apparentEquatorial
  deriving DecidableEq

/-- January day number and weekday as printed. Weekdays are numbered Monday 1
through Sunday 7, following `DayIndex.weekday`. -/
structure JanuaryLabel (lastPrintedDay : Nat) where
  day : Nat
  weekday : Int
  day_range : 1 ≤ day ∧ day ≤ lastPrintedDay
  weekday_range : 1 ≤ weekday ∧ weekday ≤ 7

/-- Interpret ordinary printed fields as a Gregorian date and check the weekday.
Overflow labels and weekday mismatches yield `none`. -/
def JanuaryLabel.gregorianDay? {lastPrintedDay : Nat} (label : JanuaryLabel lastPrintedDay)
    (year : Int) : Option DayIndex := do
  let day ← (⟨year, 1, label.day⟩ : Gregorian.CivilDate).toEpochDay?
  if DayIndex.weekday day = label.weekday then some day else none

/-- RA in hours, minutes and subdivisions of a second of time. -/
structure RightAscension (ticksPerSecond : Nat) where
  hours : Fin 24
  minutes : Fin 60
  secondTicks : Fin (60 * ticksPerSecond)

/-- Convert a displayed RA to exact angular seconds in the printed turn. -/
def RightAscension.arcseconds {ticksPerSecond : Nat} (ra : RightAscension ticksPerSecond) : ℚ :=
  15 * (3600 * (ra.hours.val : ℚ) + 60 * (ra.minutes.val : ℚ) +
    (ra.secondTicks.val : ℚ) / ticksPerSecond)

/-- A south declination in degrees, arcminutes and subdivisions of an arcsecond. -/
structure SouthDeclination (ticksPerArcsecond : Nat) where
  degrees : Fin 91
  arcminutes : Fin 60
  arcsecondTicks : Fin (60 * ticksPerArcsecond)
  pole : degrees.val = 90 → arcminutes.val = 0 ∧ arcsecondTicks.val = 0

/-- Apply the south sign to the entire sexagesimal magnitude. -/
def SouthDeclination.arcseconds {ticksPerArcsecond : Nat}
    (dec : SouthDeclination ticksPerArcsecond) : ℚ :=
  -(3600 * (dec.degrees.val : ℚ) + 60 * (dec.arcminutes.val : ℚ) +
    (dec.arcsecondTicks.val : ℚ) / ticksPerArcsecond)

namespace Maskelyne1767

def noon : GreenwichNoon := .apparentSolar

def place : SolarPlace := .tabulatedEquatorial

/-- Selected Sun columns of the January 1767 page. RA and declination have
whole seconds in their respective units. The correction is added to apparent time. -/
structure Row where
  label : JanuaryLabel 31
  rightAscension : RightAscension 1
  declination : SouthDeclination 1
  equationAddSeconds : Nat

/-- Project the printed day and weekday to the ordinary 1767 calendar date. -/
def Row.gregorianDay? (row : Row) : Option DayIndex := row.label.gregorianDay? 1767

/-- Consecutive rows with a checked, directed difference from the printed
`Diff.` column. Agreement is a premise for this interpolation profile. -/
structure EquationInterval where
  earlier : Row
  later : Row
  consecutive : later.label.day = earlier.label.day + 1
  differenceSeconds : Int
  difference_agrees :
    (earlier.equationAddSeconds : Int) + differenceSeconds = (later.equationAddSeconds : Int)

/-- The proportional rule from the 1767 Explanation, pp. 148–150.
The fraction is the printed apparent hours since the earlier Greenwich
apparent noon divided by 24. The result is the interpolated correction in
seconds of time. -/
noncomputable def EquationInterval.interpolate (interval : EquationInterval)
    (fraction : Set.Icc (0 : ℝ) 1) : ℝ :=
  (interval.earlier.equationAddSeconds : ℝ) + fraction.val * interval.differenceSeconds

end Maskelyne1767

namespace USNO1912

def noon : GreenwichNoon := .meanSolar

def place : SolarPlace := .apparentEquatorial

/-- Table II, January 1912. Hourly differences are the values described on
pp. 688–689, at Greenwich mean noon. A positive declination difference on this
page decreases the south magnitude. The equation of time is subtracted from
mean time. The mean Sun's RA is tabulated as sidereal time of mean noon. -/
structure Row where
  label : JanuaryLabel 32
  apparentRightAscension : RightAscension 100
  apparentDeclination : SouthDeclination 10
  raMillisecondDifferencePerHour : Int
  decCentiArcsecondDifferencePerHour : Int
  equationSubtractCentiseconds : Nat
  equationMillisecondDifferencePerHour : Int
  meanSunRightAscension : RightAscension 100

/-- Project only literal calendar labels. The printed January 32 remains a
table label. -/
def Row.gregorianDay? (row : Row) : Option DayIndex := row.label.gregorianDay? 1912

end USNO1912

end Silmaril.Science.Astronomy.Ephemeris.Tables
