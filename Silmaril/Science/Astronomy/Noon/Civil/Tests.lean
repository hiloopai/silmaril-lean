module

import Silmaril.Science.Astronomy.Noon.Civil.Thms
import Silmaril.Numeric.TimeScale.Thms
import Silmaril.Numeric.UnixClock.Thms
import Mathlib.Tactic.NormNum
-- Expose the standard calendar definitions to kernel reduction in these fixtures.
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

namespace Silmaril.Science.Astronomy.Noon.Civil.Tests

open Silmaril.Numeric TimeScale TimeZone

noncomputable section

private def date : Gregorian.CivilDate := ⟨2025, 6, 3⟩
private def wall : WallTime := ⟨1748952000000000000⟩
private def stamp : UnixTime := ⟨1748948400000000000⟩

-- A transition at 11:30 UTC with the new offset applied inclusively.
private def zone (initial after : Int) : Option NamedZone :=
  NamedZone.ofTransitions? "Example/Noon" ⟨1748908800⟩ ⟨1748995200⟩ initial [⟨⟨1748950200⟩, after⟩]

example : ((zone 0 3600).bind fun z => resolveNoon? z date) = some (wall, .noSolution) := by
  decide +kernel

example : ((zone 3600 0).bind fun z => resolveNoon? z date) =
    some (wall, .ambiguous stamp ⟨1748952000000000000⟩ []) := by
  decide +kernel

example : ((zone 0 3600).bind fun z => resolveNoon? z ⟨2025, 2, 30⟩) = none := by
  decide +kernel

private def utc : UTCData where
  source := ⟨"Test UTC policy", "1"⟩
  window := ⟨⟨1748908837⟩, ⟨1748995237⟩, by norm_num⟩
  schedule := ⟨37, ∅, fun _ => .positive⟩

private def tai : TAI := ⟨1748948437⟩
private def t : ℝ := 1748948400

private theorem utc_at_stamp : utc.toTAIOfTicks? stamp = some tai := by
  have hc : CivilReading.ofWall ⟨stamp.denote.ticks⟩ = ⟨date, 39600000000000⟩ := by decide +kernel
  have midnight : utc.schedule.midnight 20242 = 1748908837 := by decide +kernel
  have length : utc.schedule.dayLength 20242 = 86400 := by decide +kernel
  simp only [UTCData.toTAIOfTicks?, hc]
  apply utc.toTAI_eq_some_iff.mpr
  refine ⟨by norm_num [utc, Window.Contains, tai], utc.schedule.toTAI_eq_some_iff.mpr ?_⟩
  refine ⟨20242, by decide +kernel, ?_, ?_⟩ <;>
    norm_num [UnixClock.Schedule.validSecond, midnight, length, tai]

private def reference : TAIReference := ⟨37, utc.source⟩

example : referenceAt? utc stamp = some reference := by
  rw [referenceAt?, utc_at_stamp]
  norm_num [tai, reference, stamp, nanosecondsToSeconds,
    Timestamp.TickUnit.nanosecondsPerTick]

private def eop : EarthOrientation where
  source := ⟨"Test UT1 sample", "1"⟩
  window := utc.window
  samples := [(tai, -73 / 2)]

private theorem epoch_at_t : reference.toTAI t = tai := by
  norm_num [TAIReference.toTAI, reference, t, tai]

-- A hypothesized same-instant UT1 reading with a +0.4 s correction.
example : ∃ correction, reference.ut1Correction? eop t = some correction ∧
    |correction.value - 2 / 5| ≤ 1 / 10 := by
  have hoffset : eop.at? (reference.toTAI t) = some ⟨-73 / 2, eop.source, .publishedSample⟩ := by
    rw [epoch_at_t]
    norm_num [OffsetData.at?, eop, utc, Window.Contains, tai]
  have h := TAIReference.ut1Correction_error_le (actual := ⟨t + 2 / 5⟩) (ε := 1 / 10) hoffset
    (by rw [epoch_at_t]; norm_num [t, tai])
  simpa [t] using h

private def laterUTC : UTCData :=
  { utc with window := ⟨⟨1748948438⟩, ⟨1748995237⟩, by norm_num⟩ }

-- Earth orientation has its sample here, and the UTC policy starts one second later.
example : eop.dut1? laterUTC tai = none := by
  norm_num [EarthOrientation.dut1?, UTCData.taiMinusUTC?, laterUTC, Window.Contains, tai]

private def profile : EOTProfile := ⟨{tai}, fun _ => 60, 60, fun _ _ => by norm_num⟩
private def sample : SolarSample := ⟨⟨1 / 2, eop.source, .publishedSample⟩, 60⟩

private theorem sample_at_t : reference.solarSample? eop profile t = some sample := by
  apply TAIReference.solarSample_eq_some_iff.mpr
  refine ⟨by simp [profile, epoch_at_t], ?_, rfl⟩
  unfold TAIReference.ut1Correction?
  rw [epoch_at_t]
  norm_num [EarthOrientation.ut1?, OffsetData.at?, eop, utc, Window.Contains, tai, sample, t, Sourced.map]

private def absentProfile : EOTProfile := ⟨∅, fun _ => 0, 0, fun _ h => False.elim h⟩

example : reference.solarSample? eop absentProfile t = none := by
  simp [TAIReference.solarSample?, absentProfile]

example : reference.solarSample? eop EOTProfile.mean (t + 1) = none := by
  norm_num [TAIReference.solarSample?, TAIReference.ut1Correction?, TAIReference.toTAI,
    EOTProfile.mean, EarthOrientation.ut1?, OffsetData.at?, eop, utc, Window.Contains, tai, reference, t]

private def day : DayAssociation := ⟨nanosecondsToSeconds wall.ticks, 0, 0⟩

example : (reference.solarSample? eop profile t).map
    (fun s => signedDifference (candidate wall stamp) (s.model.frozenNoon day t)) = some (-7079 / 2) := by
  norm_num [sample_at_t, sample, SolarSample.model, SolarModel.frozenNoon, signedDifference,
    DayAssociation.solarTarget, longitudeSeconds, candidate, day, stamp, wall, nanosecondsToSeconds,
    Timestamp.TickUnit.nanosecondsPerTick]

end

end Silmaril.Science.Astronomy.Noon.Civil.Tests
