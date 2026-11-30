module

import Silmaril.Numeric.TimeScale.Thms
import Silmaril.Numeric.UnixClock.Thms
import Mathlib.Tactic.NormNum
-- Reduce the existing Gregorian and nominal-tick calendar bridge in the kernel.
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

namespace Silmaril.Numeric.TimeScale

open UnixClock (Schedule)

noncomputable section

-- Evidence available on 2026-03-25, restricted to the UTC day of the GPS epoch.
private def gpsUTC : UTCData where
  source := ⟨"IANA tzdata leap-seconds.list", "2026a, 1980-01-01 row"⟩
  window := ⟨⟨315964819⟩, ⟨316051219⟩, by norm_num⟩
  schedule := ⟨19, ∅, fun _ => .positive⟩

private def gpsEpochStamp : Timestamp.Ticks .utcInstant .second := ⟨315964800⟩

private theorem gpsEpochFromTicks : gpsUTC.toTAIOfTicks? gpsEpochStamp = some gpsEpochTAI := by
  have hc : TimeZone.CivilReading.ofWall ⟨gpsEpochStamp.denote.ticks⟩ = ⟨⟨1980, 1, 6⟩, 0⟩ := by
    decide +kernel
  have midnight : gpsUTC.schedule.midnight 3657 = 315964819 := by decide +kernel
  have length : gpsUTC.schedule.dayLength 3657 = 86400 := by decide +kernel
  simp only [UTCData.toTAIOfTicks?, hc]
  apply gpsUTC.toTAI_eq_some_iff.mpr
  refine ⟨by norm_num [gpsUTC, Window.Contains, gpsEpochTAI, taiMinusGPS], ?_⟩
  refine gpsUTC.schedule.toTAI_eq_some_iff.mpr ⟨3657, by decide +kernel, ?_, ?_⟩ <;>
    norm_num [Schedule.validSecond, midnight, length, gpsEpochTAI, taiMinusGPS]

-- A nominal UTC timestamp at the GPS epoch gives zero GPS seconds and 32.184 s after
-- its TAI reading on the TT(TAI) calendar axis.
example : (gpsUTC.toTAIOfTicks? gpsEpochStamp).map taiGPS = some ⟨0⟩ := by
  simp [gpsEpochFromTicks]

example : ((gpsUTC.toTAIOfTicks? gpsEpochStamp).map taiTTTAI).map Reading.seconds =
    some (315964819 + 32184 / 1000) := by
  norm_num [gpsEpochFromTicks, gpsEpochTAI, taiMinusGPS]

private def sampleEpoch : TAI := ⟨1748908837⟩ -- 2025-06-03 00:00:00 UTC, MJD 60829
private def sampleWindow : Window := ⟨sampleEpoch, ⟨1748995237⟩, by norm_num [sampleEpoch]⟩

-- Bulletin C 71 records TAI minus UTC = 37 s from 2017-01-01.
private def sampleUTC : UTCData where
  source := ⟨"IERS Bulletin C", "71, 2026-01-06"⟩
  window := sampleWindow
  schedule := ⟨37, ∅, fun _ => .positive⟩

example : sampleUTC.ofTAI? sampleEpoch = some ⟨⟨2025, 6, 3⟩, 0⟩ := by
  apply sampleUTC.roundtrip.mp
  apply sampleUTC.toTAI_eq_some_iff.mpr
  refine ⟨by norm_num [sampleUTC, sampleWindow, Window.Contains, sampleEpoch],
    sampleUTC.schedule.toTAI_eq_some_iff.mpr ?_⟩
  have midnight : sampleUTC.schedule.midnight 20242 = 1748908837 := by decide +kernel
  have length : sampleUTC.schedule.dayLength 20242 = 86400 := by decide +kernel
  refine ⟨20242, by decide +kernel, ?_, ?_⟩ <;>
    norm_num [Schedule.validSecond, midnight, length, sampleEpoch]

private theorem sampleLeapOffset : sampleUTC.taiMinusUTC? sampleEpoch = some 37 := by
  norm_num [UTCData.taiMinusUTC?, sampleUTC, sampleWindow, Window.Contains, sampleEpoch,
    Schedule.taiMinusUTC, Schedule.offset]

-- Bulletin B 450 gives +28.9611 ms (UT1 minus UTC) at MJD 60829.
private def eop : EarthOrientation where
  source := ⟨"IERS Bulletin B", "450, section 1 final values"⟩
  window := sampleWindow
  samples := [(sampleEpoch, 289611 / 10000000 - 37)]

example : sampleUTC.ut1MinusTAIOfUTC? sampleEpoch (289611 / 10000000) =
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

example : ((circular.utcLab? sampleUTC sampleEpoch).map (fun x => x.value.seconds)) =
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
