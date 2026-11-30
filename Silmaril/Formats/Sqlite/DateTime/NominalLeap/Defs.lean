module

public import Silmaril.Numeric.LeapAdjustment.Defs
public import Silmaril.Numeric.TimeScale.Defs

/-! # SQLite 3.54.1 nominal time versus step UTC

Normalized Gregorian labels are measured on the uniform Unix axis used by SQLite.
Physical readings use the ordinary civil branch of a versioned signed UTC history.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.DateTime.NominalLeap

open Silmaril.Numeric
open UnixClock (Schedule)

noncomputable section

/-- A normalized Gregorian label, with the day counted from 1970-01-01.
    The offset is exact and may include a fractional second. -/
structure Label where
  day : Int
  secondOfDay : ℝ

/-- A label in SQLite's documented Gregorian year range on a uniform day.
    The normalized form represents the end-of-day spelling 24:00 as the next midnight. -/
structure Label.Nominal (label : Label) : Prop where
  dayInRange : Gregorian.yearStart 0 ≤ label.day ∧ label.day < Gregorian.yearStart 10000
  ordinarySecond : 0 ≤ label.secondOfDay ∧ label.secondOfDay < 86400

/-- The exact nominal Unix coordinate of a normalized label, in seconds. -/
def Label.nominalSeconds (label : Label) : ℝ :=
  (label.day : ℝ) * 86400 + label.secondOfDay

/-- The exact Julian millisecond coordinate at Unix zero (JD 2440587.5). -/
def unixEpochJulianMilliseconds : Int := 210866760000000

/-- The exact Julian millisecond coordinate before C rounding or numeric conversion. -/
def Label.julianMilliseconds (label : Label) : ℝ :=
  unixEpochJulianMilliseconds + 1000 * label.nominalSeconds

/-- Express the normalized label with explicit Gregorian calendar fields. -/
def Label.toCivil (label : Label) : UnixClock.CivilLabel :=
  ⟨Gregorian.CivilDate.ofEpochDay label.day, label.secondOfDay⟩

/-- A label shared by SQLite's nominal calendar and the given step UTC history. -/
structure Label.Admitted (label : Label) (history : LeapAdjustment.History) : Prop where
  nominal : label.Nominal
  covered : history.supportsDay label.day
  validUTC : history.schedule.validSecond label.day label.secondOfDay

/-- A comparable endpoint with both an exact nominal reading and a supported physical instant. -/
structure Endpoint (history : LeapAdjustment.History) where
  label : Label
  admitted : label.Admitted history

/-- The physical TAI reading of the endpoint, in SI seconds from 1970-01-01 00:00:00 TAI. -/
def Endpoint.tai {history : LeapAdjustment.History} (endpoint : Endpoint history) : TimeScale.TAI :=
  ⟨(history.schedule.midnight endpoint.label.day : ℝ) + endpoint.label.secondOfDay⟩

/-- Signed physical elapsed seconds from the first endpoint to the second. -/
def physicalElapsed {history : LeapAdjustment.History} (a b : Endpoint history) : ℝ :=
  b.tai.seconds - a.tai.seconds

/-- Signed nominal elapsed seconds from the first label to the second. -/
def nominalElapsed (a b : Label) : ℝ :=
  b.nominalSeconds - a.nominalSeconds

/-- Transition midnights in the half-open crossing interval `(a, b]` on Gregorian days. -/
def crossedMidnights (schedule : Schedule) (a b : Int) : Finset Int :=
  schedule.transitions.filter fun day => a < day ∧ day ≤ b

/-- The sum of signed changes in the forward interval, negated when traversed in reverse.
    A transition midnight belongs to the day on which its new offset first applies. -/
def netAdjustment (schedule : Schedule) (a b : Int) : Int :=
  (∑ day ∈ crossedMidnights schedule a b, (schedule.leap day).seconds) -
    (∑ day ∈ crossedMidnights schedule b a, (schedule.leap day).seconds)

end

end Silmaril.Formats.Sqlite.DateTime.NominalLeap
