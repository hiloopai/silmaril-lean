module

import Silmaril.Numeric.GNSS.Thms
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Numeric.UnixClock.Thms
import Mathlib.Tactic.NormNum
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

namespace Silmaril.Numeric.GNSS

open TimeScale (GPS TAI gpsEpochTAI taiMinusGPS)
open UnixClock (Schedule iersSchedule)

noncomputable section

private theorem gps_split (g : GPS) (tag : WeekTime .gps) (h : tag.seconds = g.seconds) :
    WeekTime.ofGPS .gps g = tag := by
  have he := WeekTime.ofGPS_seconds .gps g
  have hs : (WeekTime.ofGPS .gps g).seconds = tag.seconds := by
    simpa [Axis.epochTAI, h] using he
  rw [← WeekTime.ofSeconds_seconds (WeekTime.ofGPS .gps g), hs, WeekTime.ofSeconds_seconds]

example : WeekTime.ofGPS .gps ⟨-1 / 2⟩ =
    ⟨-1, 604799 + 1 / 2, by norm_num, by norm_num⟩ := by
  apply gps_split
  norm_num [WeekTime.seconds]

private theorem gps_1024 : WeekTime.ofGPS .gps ⟨619315200⟩ =
    ⟨1024, 0, by norm_num, by norm_num⟩ := by
  apply gps_split
  norm_num [WeekTime.seconds]

private theorem gps_2048 : WeekTime.ofGPS .gps ⟨1238630400⟩ =
    ⟨2048, 0, by norm_num, by norm_num⟩ := by
  apply gps_split
  norm_num [WeekTime.seconds]

example : (WeekResidue.encode .gpsLNAV (WeekTime.ofGPS .gps ⟨619315200⟩).week).value = 0 ∧
    (WeekResidue.encode .gpsLNAV (WeekTime.ofGPS .gps ⟨1238630400⟩).week).value = 0 := by
  rw [gps_1024, gps_2048]
  decide

example : (WeekResidue.encode .gpsLNAV 1024).lift ⟨1024, 2048⟩ = .unique 1024 := by decide
example : (WeekResidue.encode .gpsLNAV 1024).lift ⟨1025, 2048⟩ = .none := by decide
example : (WeekResidue.encode .gpsLNAV 1024).lift ⟨1024, 2049⟩ = .ambiguous 1024 2048 := by decide
example : (WeekResidue.encode .gpsLNAV (-1024)).lift ⟨-1024, 0⟩ = .unique (-1024) := by
  apply WeekResidue.lift_encode_of_width
  · decide
  · exact ⟨by decide, by decide⟩
example : (WeekResidue.encode .gpsLNAV (-1)).value = 1023 := by decide
example : (WeekResidue.encode .gpsCNAV 1024).lift ⟨0, 8192⟩ = .unique 1024 := by decide
example : WeekResidue.ofNat? .gpsLNAV 1024 = none := by decide
example : TOWCount.ofNat? .gpsLNAVHOW 100800 = none := by decide
example : TOWCount.ofSeconds? .gpsLNAVHOW 604794 = some ⟨100799, by decide⟩ := by decide
example : TOWCount.ofSeconds? .gpsLNAVHOW 1 = none := by decide
example : (gpsHOWNextSubframe ⟨0, by decide⟩ 2047).week = 2048 := rfl
example : (gpsHOWNextSubframe ⟨100799, by decide⟩ 2047).week = 2047 := rfl

example (g : GPS) : (WeekTime.ofGPS .galileo g).seconds = g.seconds - 619315200 := by
  rw [WeekTime.ofGPS_seconds]
  norm_num [Axis.epochTAI, gpsEpochTAI, taiMinusGPS]

example (g : GPS) : (WeekTime.ofGPS .beiDou g).seconds = g.seconds - 820108814 := by
  rw [WeekTime.ofGPS_seconds]
  norm_num [Axis.epochTAI, gpsEpochTAI, taiMinusGPS]

example (g : GPS) : (WeekTime.ofGPS .qzss g).seconds = g.seconds := by
  simp [WeekTime.ofGPS_seconds, Axis.epochTAI]

example : iersSchedule.toTAI? ⟨⟨1999, 8, 21⟩, 86387⟩ = some (Axis.epochTAI .galileo).seconds := by
  have hmid : iersSchedule.midnight 10824 = 935193632 := by decide +kernel
  have hlen : iersSchedule.dayLength 10824 = 86400 := by decide +kernel
  apply iersSchedule.toTAI_eq_some_iff.mpr
  refine ⟨10824, by decide +kernel, ?_, ?_⟩ <;> norm_num [Axis.epochTAI, Schedule.validSecond, hmid, hlen]

example : iersSchedule.toTAI? ⟨⟨2006, 1, 1⟩, 0⟩ = some (Axis.epochTAI .beiDou).seconds := by
  have hmid : iersSchedule.midnight 13149 = 1136073633 := by decide +kernel
  have hlen : iersSchedule.dayLength 13149 = 86400 := by decide +kernel
  apply iersSchedule.toTAI_eq_some_iff.mpr
  refine ⟨13149, by decide +kernel, ?_, ?_⟩ <;> norm_num [Axis.epochTAI, Schedule.validSecond, hmid, hlen]

example : (WeekResidue.encode .galileo 4097).lift ⟨4096, 8192⟩ = .unique 4097 := by decide
example : TOWCount.ofSeconds? .galileo 604799 = some ⟨604799, by decide⟩ := by decide
example : TOWCount.ofSeconds? .galileo 604800 = none := by decide

private def ggtoUnavailable : GalileoGGTOFields :=
  ⟨65535, 4095, 255, ⟨63, by decide⟩⟩

example : ggtoUnavailable.referenceWeek? = none := by decide
example : { ggtoUnavailable with bias := 1 }.referenceWeek? = some ⟨63, by decide⟩ := by decide
example : (WeekResidue.encode .galileoGGTO 4095).lift (galileoGGTOEra 4096) = .unique 4095 := by decide
example : (WeekResidue.encode .galileoGGTO 4127).lift (galileoGGTOEra 4096) = .unique 4127 := by decide
example : (WeekResidue.encode .galileoGGTO 4128).lift (galileoGGTOEra 4096) = .none := by decide

example : (WeekResidue.encode .beiDouB1C 8192).lift ⟨8192, 16384⟩ = .unique 8192 := by decide
example : (WeekResidue.encode .beiDouB2a 8193).lift ⟨8192, 16384⟩ = .unique 8193 := by decide
example : B1CTOW.ofSeconds? 604782 = some ⟨167, 199⟩ := by decide
example : B1CTOW.ofSeconds? 604800 = none := by decide
example : B1CTOW.ofSeconds? 3 = none := by decide
example : TOWCount.ofSeconds? .beiDouB2a 604797 = some ⟨201599, by decide⟩ := by decide
example : TOWCount.ofSeconds? .beiDouB2a 604798 = none := by decide
example : BeiDouBGTOTarget.ofId 0 = .unavailable := by decide
example : BeiDouBGTOTarget.ofId 2 = .galileo := by decide
example : BeiDouBGTOTarget.ofId 7 = .reserved := by decide

example : (WeekResidue.encode .qzssLNAV 2048).lift ⟨2048, 3072⟩ = .unique 2048 := by decide
example : TOWCount.ofSeconds? .qzssLNAVHOW 604794 = some ⟨100799, by decide⟩ := by decide
example : (qzssHOWNextSubframe ⟨0, by decide⟩ 2047).week = 2048 := rfl

example : GLONASS.DayLabel.ofUTC 17166 86400 = ⟨17167, .leapSecond 0⟩ := by
  norm_num [GLONASS.DayLabel.ofUTC]

example : GLONASS.DayLabel.ofUTC 17167 0 = ⟨17167, .ordinary 10800⟩ := by
  norm_num [GLONASS.DayLabel.ofUTC]

example : (⟨17167, .leapSecond (1 / 2)⟩ : GLONASS.DayLabel).toTAI? iersSchedule =
    some ⟨1483228836 + 1 / 2⟩ := by
  have hmid : iersSchedule.midnight 17166 = 1483142436 := by decide +kernel
  have hlen : iersSchedule.dayLength 17166 = 86401 := by decide +kernel
  have hu : iersSchedule.toTAI? ⟨Gregorian.CivilDate.ofEpochDay 17166, 86400 + 1 / 2⟩ =
      some (1483228836 + 1 / 2) := by
    apply iersSchedule.toTAI_eq_some_iff.mpr
    refine ⟨17166, Gregorian.CivilDate.toEpochDay?_ofEpochDay _, ?_, ?_⟩ <;>
      norm_num [Schedule.validSecond, hmid, hlen]
  have hl : (⟨17167, .leapSecond (1 / 2)⟩ : GLONASS.DayLabel).toUTC? =
      some ⟨Gregorian.CivilDate.ofEpochDay 17166, 86400 + 1 / 2⟩ := by
    norm_num [GLONASS.DayLabel.toUTC?]
  simp only [GLONASS.DayLabel.toTAI?, hl, Option.bind_some, hu, Option.map_some]

end

end Silmaril.Numeric.GNSS
