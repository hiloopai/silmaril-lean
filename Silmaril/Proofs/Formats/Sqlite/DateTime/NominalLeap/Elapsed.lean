module

public import Silmaril.Formats.Sqlite.DateTime.NominalLeap.Defs
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Numeric.LeapAdjustment.Thms
import Silmaril.Numeric.UnixClock.Thms
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Formats.Sqlite.DateTime.NominalLeap

open Silmaril.Formats.Sqlite.DateTime.NominalLeap
open Silmaril.Numeric
open UnixClock (Schedule)

variable {history : LeapAdjustment.History}

theorem civilToUnix_eq_some {label : Label} (h : label.Nominal) :
    UnixClock.civilToUnix? label.toCivil = some label.nominalSeconds := by
  apply (UnixClock.nominalSchedule.toTAI_eq_some_iff).2
  refine ⟨label.day, Gregorian.CivilDate.toEpochDay?_ofEpochDay _, ?_, ?_⟩
  · simpa [Label.toCivil, Schedule.validSecond, Schedule.dayLength, Schedule.adjustment,
      UnixClock.nominalSchedule] using h.ordinarySecond
  · simp [Label.nominalSeconds, Label.toCivil, Schedule.midnight, Schedule.offset,
      UnixClock.nominalSchedule]

theorem toTAI_eq_some (endpoint : Endpoint history) :
    history.schedule.toTAI? endpoint.label.toCivil = some endpoint.tai.seconds := by
  apply (history.schedule.toTAI_eq_some_iff).2
  exact ⟨endpoint.label.day, Gregorian.CivilDate.toEpochDay?_ofEpochDay _,
    endpoint.admitted.validUTC, rfl⟩

theorem sharp_tai (endpoint : Endpoint history) :
    history.schedule.sharp endpoint.tai.seconds = endpoint.label.nominalSeconds :=
  history.schedule.sharp_toTAI (toTAI_eq_some endpoint)
    (Gregorian.CivilDate.toEpochDay?_ofEpochDay _)

private theorem tai_bounds (endpoint : Endpoint history) :
    (history.schedule.midnight endpoint.label.day : ℝ) ≤ endpoint.tai.seconds ∧
      endpoint.tai.seconds < (history.schedule.midnight (endpoint.label.day + 1) : ℝ) := by
  change _ ≤ (_ : ℝ) + endpoint.label.secondOfDay ∧
    (_ : ℝ) + endpoint.label.secondOfDay < _
  rw [history.schedule.midnight_succ, Int.cast_add]
  exact ⟨le_add_of_nonneg_right endpoint.admitted.validUTC.1,
    add_lt_add_right endpoint.admitted.validUTC.2 _⟩

theorem tai_mem_domain (endpoint : Endpoint history) : endpoint.tai.seconds ∈ history.domain := by
  rw [history.mem_domain_iff,
    (history.schedule.dayAt_eq_iff).2 (tai_bounds endpoint)]
  exact endpoint.admitted.covered

private theorem midnight_le_tai_iff (endpoint : Endpoint history) (d : Int) :
    (history.schedule.midnight d : ℝ) ≤ endpoint.tai.seconds ↔ d ≤ endpoint.label.day := by
  constructor
  · intro h
    by_contra hd
    have hm := history.schedule.midnight_strictMono.monotone
      (show endpoint.label.day + 1 ≤ d by omega)
    exact (not_lt_of_ge h) (lt_of_lt_of_le (tai_bounds endpoint).2 (by exact_mod_cast hm))
  · intro hd
    have hm := history.schedule.midnight_strictMono.monotone hd
    exact le_trans (by exact_mod_cast hm) (tai_bounds endpoint).1

theorem mem_crossedMidnights_iff (a b : Endpoint history) (d : Int) :
    d ∈ crossedMidnights history.schedule a.label.day b.label.day ↔
      d ∈ history.schedule.transitions ∧ a.tai.seconds < (history.schedule.midnight d : ℝ) ∧
        (history.schedule.midnight d : ℝ) ≤ b.tai.seconds := by
  rw [crossedMidnights, Finset.mem_filter, ← not_le (a := d) (b := a.label.day),
    ← midnight_le_tai_iff a, not_le, midnight_le_tai_iff b]

private theorem crossedMidnights_eq_empty (s : Schedule) {a b : Int} (h : b ≤ a) :
    crossedMidnights s a b = ∅ := by
  apply Finset.filter_false_of_mem
  intro d _
  exact fun hd => (not_lt_of_ge (hd.2.trans h)) hd.1

theorem netAdjustment_of_le (s : Schedule) {a b : Int} (h : a ≤ b) :
    netAdjustment s a b = ∑ d ∈ crossedMidnights s a b, (s.leap d).seconds := by
  rw [netAdjustment, crossedMidnights_eq_empty s h, Finset.sum_empty, sub_zero]

private theorem offset_sub_of_le (s : Schedule) {a b : Int} (h : a ≤ b) :
    s.offset b - s.offset a = ∑ d ∈ crossedMidnights s a b, (s.leap d).seconds := by
  rw [Schedule.offset, Schedule.offset, crossedMidnights, Finset.sum_filter,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases ha : d ≤ a
  · simp [ha, ha.trans h, not_lt_of_ge ha]
  · simp [ha, lt_of_not_ge ha]

theorem netAdjustment_swap (s : Schedule) (a b : Int) :
    netAdjustment s b a = -netAdjustment s a b := by
  unfold netAdjustment
  omega

private theorem offset_sub_eq_netAdjustment (s : Schedule) (a b : Int) :
    s.offset b - s.offset a = netAdjustment s a b := by
  rcases le_total a b with h | h
  · rw [netAdjustment_of_le s h, offset_sub_of_le s h]
  · rw [netAdjustment_swap s b a, netAdjustment_of_le s h, ← offset_sub_of_le s h]
    omega

theorem elapsed_discrepancy (a b : Endpoint history) :
    physicalElapsed a b - nominalElapsed a.label b.label =
      (netAdjustment history.schedule a.label.day b.label.day : ℝ) := by
  rw [← offset_sub_eq_netAdjustment]
  unfold physicalElapsed nominalElapsed Endpoint.tai Label.nominalSeconds Schedule.midnight
  push_cast
  ring

private theorem sum_abs_eq_card (s : Schedule) (days : Finset Int) :
    (∑ d ∈ days, |(s.leap d).seconds|) = (days.card : Int) := by
  have h (d : Int) : |(s.leap d).seconds| = 1 := by cases s.leap d <;> decide
  simp [h]

private theorem abs_netAdjustment_le (s : Schedule) (a b : Int) :
    |netAdjustment s a b| ≤ (crossedMidnights s (min a b) (max a b)).card := by
  have bound {a b : Int} (h : a ≤ b) :
      |netAdjustment s a b| ≤ (crossedMidnights s a b).card := by
    rw [netAdjustment_of_le s h, ← sum_abs_eq_card s (crossedMidnights s a b)]
    exact Finset.abs_sum_le_sum_abs _ _
  rcases le_total a b with h | h
  · simpa [min_eq_left h, max_eq_right h] using bound h
  · rw [min_eq_right h, max_eq_left h, netAdjustment_swap s b a, abs_neg]
    exact bound h

theorem abs_elapsed_discrepancy_le (a b : Endpoint history) :
    |physicalElapsed a b - nominalElapsed a.label b.label| ≤
      (crossedMidnights history.schedule (min a.label.day b.label.day)
        (max a.label.day b.label.day)).card := by
  rw [elapsed_discrepancy]
  exact_mod_cast abs_netAdjustment_le history.schedule a.label.day b.label.day

theorem midnight_elapsed (a b : Endpoint history)
    (ha : a.label.secondOfDay = 0) (hb : b.label.secondOfDay = 0) :
    physicalElapsed a b = ((b.label.day - a.label.day : Int) : ℝ) * 86400 +
      (netAdjustment history.schedule a.label.day b.label.day : ℝ) := by
  have h := elapsed_discrepancy a b
  unfold nominalElapsed Label.nominalSeconds at h
  push_cast
  rw [ha, hb, add_zero, add_zero] at h
  linarith

theorem consecutive_midnight_elapsed (a b : Endpoint history)
    (ha : a.label.secondOfDay = 0) (hb : b.label.secondOfDay = 0)
    (hday : b.label.day = a.label.day + 1) :
    physicalElapsed a b = 86400 + (history.schedule.adjustment b.label.day : ℝ) := by
  rw [midnight_elapsed a b ha hb, ← offset_sub_eq_netAdjustment, hday,
    LeapAdjustment.offset_succ_eq, add_sub_cancel_left]
  norm_num

theorem midnight_day_discrepancy (a b : Endpoint history)
    (ha : a.label.secondOfDay = 0) (hb : b.label.secondOfDay = 0) :
    physicalElapsed a b / 86400 - ((b.label.day - a.label.day : Int) : ℝ) =
      (netAdjustment history.schedule a.label.day b.label.day : ℝ) / 86400 := by
  rw [midnight_elapsed a b ha hb]
  ring

theorem julianMilliseconds_elapsed (a b : Label) :
    b.julianMilliseconds - a.julianMilliseconds = 1000 * nominalElapsed a b := by
  unfold Label.julianMilliseconds nominalElapsed
  ring

end Silmaril.Proofs.Formats.Sqlite.DateTime.NominalLeap
