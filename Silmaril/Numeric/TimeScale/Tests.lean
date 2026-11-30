module

import Silmaril.Numeric.TimeScale.Thms
import Silmaril.Numeric.UnixClock.Thms
import Mathlib.Tactic.NormNum
-- Reduce the existing Gregorian and nominal-tick calendar bridge in the kernel.
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

namespace Silmaril.Numeric.TimeScale

open UnixClock (iersSchedule Schedule)

noncomputable section

-- Use the July 2026 snapshot retrospectively for the 1980 and 2025 examples.
private def utc : UTCData where
  source := ⟨"IERS Leap_Second.dat", "Bulletin C 72"⟩
  window := ⟨⟨63072010⟩, ⟨1814140837⟩, by norm_num⟩
  schedule := iersSchedule

private def gpsEpochStamp : Timestamp.Ticks .utcInstant .second := ⟨315964800⟩

private theorem gpsEpochFromTicks : utc.toTAIOfTicks? gpsEpochStamp = some gpsEpochTAI := by
  have hc : TimeZone.CivilReading.ofWall ⟨gpsEpochStamp.denote.ticks⟩ = ⟨⟨1980, 1, 6⟩, 0⟩ := by
    decide +kernel
  have midnight : iersSchedule.midnight 3657 = 315964819 := by decide +kernel
  have length : iersSchedule.dayLength 3657 = 86400 := by decide +kernel
  simp only [UTCData.toTAIOfTicks?, hc]
  apply utc.toTAI_eq_some_iff.mpr
  refine ⟨by norm_num [utc, Window.Contains, gpsEpochTAI, taiMinusGPS], ?_⟩
  refine iersSchedule.toTAI_eq_some_iff.mpr ⟨3657, by decide +kernel, ?_, ?_⟩ <;>
    norm_num [Schedule.validSecond, midnight, length, gpsEpochTAI, taiMinusGPS]

-- A nominal UTC timestamp at the GPS epoch gives zero GPS seconds and 32.184 s after
-- its TAI reading on the TT(TAI) calendar axis.
example : (utc.toTAIOfTicks? gpsEpochStamp).map taiGPS = some ⟨0⟩ := by
  simp [gpsEpochFromTicks]

example : ((utc.toTAIOfTicks? gpsEpochStamp).map taiTTTAI).map Reading.seconds =
    some (315964819 + 32184 / 1000) := by
  norm_num [gpsEpochFromTicks, gpsEpochTAI, taiMinusGPS]

private def sampleEpoch : TAI := ⟨1748908837⟩ -- 2025-06-03 00:00:00 UTC, MJD 60829
private def sampleWindow : Window := ⟨sampleEpoch, ⟨1748995237⟩, by norm_num [sampleEpoch]⟩

private theorem sampleLeapOffset : utc.taiMinusUTC? sampleEpoch = some 37 := by
  have midnight : iersSchedule.midnight 20242 = 1748908837 := by decide +kernel
  have nextMidnight : iersSchedule.midnight 20243 = 1748995237 := by decide +kernel
  have hday : iersSchedule.dayAt sampleEpoch.seconds = 20242 :=
    iersSchedule.dayAt_eq_iff.mpr (by norm_num [sampleEpoch, midnight, nextMidnight])
  simp only [UTCData.taiMinusUTC?, utc, Window.Contains, sampleEpoch] at hday ⊢
  norm_num [Schedule.taiMinusUTC, hday]
  decide +kernel

-- Bulletin B 450 gives +28.9611 ms (UT1 minus UTC) at MJD 60829.
private def eop : EarthOrientation where
  source := ⟨"IERS Bulletin B", "450, section 1 final values"⟩
  window := sampleWindow
  samples := [(sampleEpoch, 289611 / 10000000 - 37)]

example : utc.ut1MinusTAIOfUTC? sampleEpoch (289611 / 10000000) =
    some (289611 / 10000000 - 37) := by
  norm_num [UTCData.ut1MinusTAIOfUTC?, sampleLeapOffset]

example : ((eop.ut1? sampleEpoch).map (fun x => x.value.seconds)) =
    some (1748908800 + 289611 / 10000000) := by
  norm_num [EarthOrientation.ut1?, OffsetData.at?, eop, sampleWindow, Window.Contains,
    sampleEpoch, Sourced.map]

-- Circular T 450 gives UTC minus UTC(NIST) = -0.9 ns at the same epoch.
private def circular : CircularT "NIST" where
  source := ⟨"BIPM Circular T", "450, section 1"⟩
  window := sampleWindow
  samples := [(sampleEpoch, -9 / 10000000000)]

example : ((circular.utcLab? utc sampleEpoch).map (fun x => x.value.seconds)) =
    some (1748908800 + 9 / 10000000000) := by
  unfold CircularT.utcLab?
  rw [sampleLeapOffset]
  norm_num [OffsetData.at?, circular,
    sampleWindow, Window.Contains, sampleEpoch, Sourced.map]

-- A sample supplies no value between samples or at the exclusive endpoint.
example : eop.ut1? ⟨1748908838⟩ = none := by
  norm_num [EarthOrientation.ut1?, OffsetData.at?, eop, sampleWindow, Window.Contains, sampleEpoch]

example : eop.at? sampleWindow.stop = none :=
  eop.at?_outside (by norm_num [eop, sampleWindow, Window.Contains])

end

end Silmaril.Numeric.TimeScale
