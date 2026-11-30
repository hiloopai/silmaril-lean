module

import Silmaril.Formats.Sqlite.DateTime.NominalLeap.Thms
import Silmaril.Numeric.UnixClock.Thms
import Mathlib.Tactic.NormNum
-- Expose Std calendar arithmetic for kernel reduction of the Gregorian test dates.
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

namespace Silmaril.Formats.Sqlite.DateTime.NominalLeap

open Silmaril.Numeric
open LeapAdjustment (History iersC72)

noncomputable section

private def midnight (history : History) (day : Int)
    (hrange : Gregorian.yearStart 0 ≤ day ∧ day < Gregorian.yearStart 10000)
    (hday : history.supportsDay day) : Endpoint history :=
  ⟨⟨day, 0⟩, ⟨⟨hrange, le_rfl, by norm_num⟩, hday, le_rfl, by
    have h := (history.schedule.dayLength_bounds day).1
    have hp : 0 < history.schedule.dayLength day := by omega
    change (0 : ℝ) < (history.schedule.dayLength day : ℝ)
    exact_mod_cast hp⟩⟩

private def lastOrdinary2016 : Endpoint iersC72 where
  label := ⟨17166, 86399⟩
  admitted := ⟨⟨by decide, by norm_num⟩, by decide, by
    have h : iersC72.schedule.dayLength 17166 = 86401 := by decide
    change 0 ≤ (86399 : ℝ) ∧ 86399 < (iersC72.schedule.dayLength 17166 : ℝ)
    norm_num [h]⟩

private def first2017 : Endpoint iersC72 := midnight _ 17167 (by decide) (by decide)

example : (⟨2016, 12, 31⟩ : Gregorian.CivilDate).toEpochDay? = some 17166 := by decide +kernel
example : (⟨2017, 1, 1⟩ : Gregorian.CivilDate).toEpochDay? = some 17167 := by decide +kernel

example : nominalElapsed lastOrdinary2016.label first2017.label = 1 := by
  norm_num [nominalElapsed, Label.nominalSeconds, lastOrdinary2016, first2017, midnight]

example : physicalElapsed lastOrdinary2016 first2017 -
    nominalElapsed lastOrdinary2016.label first2017.label = 1 := by
  have h : netAdjustment iersC72.schedule 17166 17167 = 1 := by decide
  rw [elapsed_discrepancy]
  change (netAdjustment iersC72.schedule 17166 17167 : ℝ) = 1
  norm_num [h]

example : physicalElapsed first2017 lastOrdinary2016 -
    nominalElapsed first2017.label lastOrdinary2016.label = -1 := by
  have h : netAdjustment iersC72.schedule 17167 17166 = -1 := by decide
  rw [elapsed_discrepancy]
  change (netAdjustment iersC72.schedule 17167 17166 : ℝ) = -1
  norm_num [h]

-- At the upper boundary the transition counts, and at the lower boundary it has passed.
example : 17167 ∈ crossedMidnights iersC72.schedule lastOrdinary2016.label.day
    first2017.label.day := by decide
example : 17167 ∉ crossedMidnights iersC72.schedule first2017.label.day
    first2017.label.day := by decide

example : iersC72.schedule.validSecond 17166 (86400 + 1 / 2) ∧
    ¬ (⟨17166, 86400 + 1 / 2⟩ : Label).Admitted iersC72 := by
  have h : iersC72.schedule.dayLength 17166 = 86401 := by decide
  exact ⟨by norm_num [UnixClock.Schedule.validSecond, h],
    Label.not_admitted_of_leapSecond (by norm_num)⟩

-- C 72 supports midnight at the start and excludes midnight at expiry.
example : iersC72.supportsDay 730 ∧ iersC72.supportsDay 20996 := by decide
example : iersC72.startTAI = 63072010 ∧ iersC72.endTAI = 1814140837 := by decide
example : ¬ (⟨729, 0⟩ : Label).Admitted iersC72 :=
  fun h => (by decide : ¬ iersC72.supportsDay 729) h.covered
example : ¬ (⟨20997, 0⟩ : Label).Admitted iersC72 :=
  fun h => (by decide : ¬ iersC72.supportsDay 20997) h.covered

private def signedHistory : History where
  source := ⟨"synthetic", "", ""⟩
  schedule := ⟨40, {2, 4}, fun day => if day = 2 then .positive else .negative⟩
  firstDay := 1
  endDay := 5
  nonempty := by decide
  transitions_interior := by
    intro day hd
    simp at hd
    omega

private def shortDayStart : Endpoint signedHistory := midnight _ 3 (by decide) (by decide)
private def shortDayEnd : Endpoint signedHistory := midnight _ 4 (by decide) (by decide)
private def longDayStart : Endpoint signedHistory := midnight _ 1 (by decide) (by decide)

example : physicalElapsed shortDayStart shortDayEnd = 86399 := by
  have h : signedHistory.schedule.adjustment 4 = -1 := by decide
  rw [consecutive_midnight_elapsed shortDayStart shortDayEnd rfl rfl rfl]
  change 86400 + (signedHistory.schedule.adjustment 4 : ℝ) = 86399
  norm_num [h]

example : physicalElapsed shortDayStart shortDayEnd / 86400 - 1 = -(1 : ℝ) / 86400 := by
  have h : netAdjustment signedHistory.schedule 3 4 = -1 := by decide
  have hd := midnight_day_discrepancy shortDayStart shortDayEnd rfl rfl
  change physicalElapsed shortDayStart shortDayEnd / 86400 - ((4 - 3 : Int) : ℝ) =
    (netAdjustment signedHistory.schedule 3 4 : ℝ) / 86400 at hd
  norm_num [h] at hd ⊢
  exact hd

example : physicalElapsed longDayStart shortDayEnd -
    nominalElapsed longDayStart.label shortDayEnd.label = 0 := by
  rw [elapsed_discrepancy]
  have h : netAdjustment signedHistory.schedule 1 4 = 0 := by decide
  change (netAdjustment signedHistory.schedule 1 4 : ℝ) = 0
  norm_num [h]

example : (crossedMidnights signedHistory.schedule 1 4).card = 2 := by decide

example : (⟨3, 86399 + 1 / 2⟩ : Label).Nominal ∧
    ¬ (⟨3, 86399 + 1 / 2⟩ : Label).Admitted signedHistory :=
  ⟨⟨by decide, by norm_num⟩,
    Label.not_admitted_of_deletedSecond (by decide) (by norm_num)⟩

end

end Silmaril.Formats.Sqlite.DateTime.NominalLeap
