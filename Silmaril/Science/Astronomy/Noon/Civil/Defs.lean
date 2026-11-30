module

public import Silmaril.Science.Astronomy.Noon.Defs
public import Silmaril.Numeric.TimeScale.Defs
public import Silmaril.Numeric.TimeZone.Named.Defs

/-! # Civil noon candidates and supported time-scale samples -/

@[expose] public section

namespace Silmaril.Science.Astronomy.Noon.Civil

open Silmaril.Numeric
open TimeZone

noncomputable section

/-- Local 12:00 on a Gregorian date, using the existing wall-time coordinate. -/
def noonWall? (date : Gregorian.CivilDate) : Option WallTime :=
  (⟨date, nanosecondsPerDay / 2⟩ : CivilReading).toWall?

/-- Invalid dates return `none`. For valid dates the result retains every
    candidate covered by the named zone, including all candidates of a fold. -/
def resolveNoon? (zone : NamedZone) (date : Gregorian.CivilDate) : Option (WallTime × LocalResolution) :=
  (noonWall? date).map fun wall => (wall, zone.resolveLocal wall)

def nanosecondsToSeconds (ns : ℤ) : ℝ :=
  (ns : ℝ) / (Timestamp.TickUnit.second.nanosecondsPerTick : ℝ)

/-- Embed a nominal preimage into the comparison model. The wall minus the
    instant is its east-positive offset. -/
def candidate (wall : WallTime) (instant : UnixTime) : CivilCandidate (nanosecondsToSeconds wall.ticks) :=
  let t := nanosecondsToSeconds instant.ticks
  let target := nanosecondsToSeconds wall.ticks
  ⟨t, target - t, by rw [add_comm t, sub_add_cancel]⟩

/-- A supported resolution supplies the candidate set. Global completeness
    is a separate caller proposition about the requested wall reading. -/
def candidateSet (wall : WallTime) (resolution : LocalResolution) (complete : Prop) :
    CivilCandidates (nanosecondsToSeconds wall.ticks) :=
  ⟨candidate wall '' {instant | instant ∈ resolution.candidates}, complete⟩

/-- A TAI coordinate translated by a constant so that it agrees with nominal
    Unix seconds at one ordinary UTC anchor. Differences on it are elapsed seconds. -/
structure TAIReference where
  taiMinusReference : ℝ
  utcSource : TimeScale.Source

def TAIReference.toTAI (reference : TAIReference) (t : ℝ) : TimeScale.TAI :=
  ⟨t + reference.taiMinusReference⟩

def TAIReference.ofTAI (reference : TAIReference) (t : TimeScale.TAI) : ℝ :=
  t.seconds - reference.taiMinusReference

/-- Anchor at a civil candidate by applying the declared UTC policy to its
    nominal Unix stamp. An unsupported or deleted UTC label gives `none`. -/
def referenceAt? (utc : TimeScale.UTCData) (stamp : UnixTime) : Option TAIReference :=
  (utc.toTAIOfTicks? stamp).map fun tai => ⟨tai.seconds - nanosecondsToSeconds stamp.ticks, utc.source⟩

/-- UT1 minus the common reference coordinate, preserving the input source
    and sample origin. It is DUT1 when the current TAI−UTC equals the anchor's shift. -/
def TAIReference.ut1Correction? (reference : TAIReference) (eop : TimeScale.EarthOrientation) (t : ℝ) :
    Option (TimeScale.Sourced ℝ) :=
  (eop.ut1? (reference.toTAI t)).map (TimeScale.Sourced.map fun ut1 => ut1.seconds - t)

/-- A caller's apparent-minus-mean EOT in seconds on an explicit TAI support.
    Any conversion to calendar, TT or ephemeris inputs is part of the supplied profile. -/
structure EOTProfile where
  support : Set TimeScale.TAI
  seconds : TimeScale.TAI → ℝ
  bound : ℝ
  abs_le : ∀ t ∈ support, |seconds t| ≤ bound

def EOTProfile.mean : EOTProfile := ⟨Set.univ, fun _ => 0, 0, fun _ _ => by rw [abs_zero]⟩

structure SolarSample where
  ut1Correction : TimeScale.Sourced ℝ
  eotSeconds : ℝ

/-- Use the sample's two corrections as constants to compute frozen noon. -/
def SolarSample.model (sample : SolarSample) : SolarModel :=
  ⟨fun _ => sample.ut1Correction.value, fun _ => sample.eotSeconds⟩

/-- Evaluate at one common physical instant, on the intersection of the
    EOT profile and the available Earth-orientation samples or estimates. -/
def TAIReference.solarSample? (reference : TAIReference) (eop : TimeScale.EarthOrientation)
    (profile : EOTProfile) (t : ℝ) : Option SolarSample := by
  classical
  exact if reference.toTAI t ∈ profile.support then
    (reference.ut1Correction? eop t).map fun u => ⟨u, profile.seconds (reference.toTAI t)⟩
  else none

end

end Silmaril.Science.Astronomy.Noon.Civil
