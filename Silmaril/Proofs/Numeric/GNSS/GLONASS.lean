module

public import Silmaril.Numeric.GNSS.Defs
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Numeric.UnixClock.Thms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

namespace Silmaril.Proofs.Numeric.GNSS

open Silmaril.Numeric
open Silmaril.Numeric.GNSS.GLONASS
open Silmaril.Numeric.Gregorian (CivilDate)

private theorem toUTC_ofUTC (day : Int) (second : ℝ) (h0 : 0 ≤ second) (h1 : second < 86401) :
    (DayLabel.ofUTC day second).toUTC? = some ⟨CivilDate.ofEpochDay day, second⟩ := by
  unfold DayLabel.ofUTC
  split
  · rename_i h
    have hf : 0 ≤ second - 86400 ∧ second - 86400 < 1 := ⟨by linarith, by linarith⟩
    have hd : day + 1 - 1 = day := by omega
    have hs : 86400 + (second - 86400) = second := by linarith
    simp [DayLabel.toUTC?, hf, hd, hs]
  · rename_i h
    split
    · rename_i hl
      have hb : 0 ≤ second - 75600 ∧ second - 75600 < 86400 := ⟨by linarith, by linarith⟩
      have hm : second - 75600 < 10800 := by linarith
      have hd : day + 1 - 1 = day := by omega
      simp [DayLabel.toUTC?, hb, hm, hd]
    · rename_i hm
      have hb : 0 ≤ second + 10800 ∧ second + 10800 < 86400 := ⟨by linarith, by linarith⟩
      have hl : ¬ second + 10800 < 10800 := by linarith
      simp [DayLabel.toUTC?, hb, hl]

private theorem ofUTC_of_toUTC {label : DayLabel} {utc : UnixClock.CivilLabel}
    (h : label.toUTC? = some utc) :
    ∃ day, utc.date = CivilDate.ofEpochDay day ∧ DayLabel.ofUTC day utc.secondOfDay = label := by
  rcases label with ⟨day, time⟩
  cases time with
  | ordinary second =>
    change (if 0 ≤ second ∧ second < 86400 then
      if second < 10800 then some ⟨CivilDate.ofEpochDay (day - 1), second + 75600⟩
      else some ⟨CivilDate.ofEpochDay day, second - 10800⟩
      else none) = some utc at h
    by_cases hb : 0 ≤ second ∧ second < 86400
    · rw [ite_eq_left hb] at h
      by_cases hl : second < 10800
      · rw [ite_eq_left hl] at h
        cases h
        refine ⟨day - 1, rfl, ?_⟩
        have hu : ¬ 86400 ≤ second + 75600 := by linarith
        have hm : 75600 ≤ second + 75600 := by linarith [hb.1]
        have hd : day - 1 + 1 = day := by omega
        simp [DayLabel.ofUTC, hu, hm, hd]
      · rw [ite_eq_right hl] at h
        cases h
        refine ⟨day, rfl, ?_⟩
        have hu : ¬ 86400 ≤ second - 10800 := by linarith [hb.2]
        have hm : ¬ 75600 ≤ second - 10800 := by linarith [hb.2]
        simp [DayLabel.ofUTC, hu, hm]
    · rw [ite_eq_right hb] at h
      cases h
  | leapSecond fraction =>
    change (if 0 ≤ fraction ∧ fraction < 1 then
      some ⟨CivilDate.ofEpochDay (day - 1), 86400 + fraction⟩ else none) = some utc at h
    by_cases hb : 0 ≤ fraction ∧ fraction < 1
    · rw [ite_eq_left hb] at h
      cases h
      refine ⟨day - 1, rfl, ?_⟩
      have hl : 86400 ≤ 86400 + fraction := by linarith [hb.1]
      have hd : day - 1 + 1 = day := by omega
      have hs : 86400 + fraction - 86400 = fraction := by linarith
      simp [DayLabel.ofUTC, hl, hd, hs]
    · rw [ite_eq_right hb] at h
      cases h

private theorem glonass_encode_decoded (schedule : UnixClock.Schedule) (t : TimeScale.TAI) :
    (DayLabel.ofTAI schedule t).toTAI? schedule = some t := by
  have h := schedule.toTAI_ofTAI t.seconds
  obtain ⟨day, hd, hs, -⟩ := schedule.toTAI_eq_some_iff.mp h
  have hu : (schedule.ofTAI t.seconds).secondOfDay < 86401 :=
    hs.2.trans_le (by exact_mod_cast (schedule.dayLength_bounds day).2)
  unfold DayLabel.toTAI? DayLabel.ofTAI
  rw [toUTC_ofUTC _ _ hs.1 hu]
  change (schedule.toTAI? (schedule.ofTAI t.seconds)).map TimeScale.Reading.mk = some t
  rw [h]
  rfl

private theorem glonass_decode_encoded (schedule : UnixClock.Schedule) {label : DayLabel}
    {t : TimeScale.TAI} (h : label.toTAI? schedule = some t) :
    DayLabel.ofTAI schedule t = label := by
  unfold DayLabel.toTAI? at h
  cases hu : label.toUTC? with
  | none => simp [hu] at h
  | some utc =>
    rcases ofUTC_of_toUTC hu with ⟨day, hdate, hlabel⟩
    cases ht : schedule.toTAI? utc with
    | none => simp [hu, ht] at h
    | some seconds =>
      rw [hu] at h
      change (schedule.toTAI? utc).map TimeScale.Reading.mk = some t at h
      rw [ht] at h
      cases h
      have hc := schedule.ofTAI_toTAI ht
      have hd := congrArg (fun x : UnixClock.CivilLabel => x.date.toEpochDay?) hc
      change (CivilDate.ofEpochDay (schedule.dayAt seconds)).toEpochDay? = utc.date.toEpochDay? at hd
      rw [hdate, CivilDate.toEpochDay?_ofEpochDay, CivilDate.toEpochDay?_ofEpochDay] at hd
      simpa only [DayLabel.ofTAI, Option.some.inj hd, hc] using hlabel

theorem glonass_roundtrip (schedule : UnixClock.Schedule) {label : DayLabel} {t : TimeScale.TAI} :
    label.toTAI? schedule = some t ↔ DayLabel.ofTAI schedule t = label :=
  ⟨glonass_decode_encoded schedule, fun h => h ▸ glonass_encode_decoded schedule t⟩

end Silmaril.Proofs.Numeric.GNSS
