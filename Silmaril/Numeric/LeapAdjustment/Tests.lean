module

import Silmaril.Numeric.LeapAdjustment.Thms
import Silmaril.Numeric.UnixClock.Thms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

namespace Silmaril.Numeric.LeapAdjustment

open UnixClock
open Gregorian (CivilDate)
open scoped ENNReal

example : iersC71.startTAI = 63072010 ∧ iersC71.endTAI = 1798416037 := by decide +kernel
example : iersC72.startTAI = 63072010 ∧ iersC72.endTAI = 1814140837 := by decide +kernel

example : (⟨2026, 12, 28⟩ : CivilDate).toEpochDay? = some iersC71.endDay := by decide +kernel
example : (⟨2027, 6, 28⟩ : CivilDate).toEpochDay? = some iersC72.endDay := by decide +kernel
example : (⟨2027, 5, 20⟩ : CivilDate).toEpochDay? =
    some LaterResolution5.effectiveDay := by decide +kernel

-- Each numbered bulletin covers the specific no-adjustment decision on its own midnight.
example : iersC71.adjustment? 20635 = some 0 := by decide +kernel
example : iersC72.adjustment? 20819 = some 0 := by decide +kernel
example : iersC71.adjustment? 20819 = none := by decide +kernel
example : iersC72.adjustment? iersC72.endDay = none := by decide +kernel

example : iersC71.adjustment? c71LastInsertionDay = some 1 := by decide +kernel

-- A finite candidate with a later deletion preserves the last positive insertion.
private def withDeletion : Schedule :=
  { iersC71.schedule with
    transitions := insert 22000 iersC71.schedule.transitions
    leap := fun d => if d = 22000 then .negative else iersC71.schedule.leap d }

private theorem withDeletion_prefix :
    AgreesThrough withDeletion iersC71.schedule c71LastInsertionDay := by
  refine ⟨rfl, fun d hd => ?_⟩
  have hn : d ≠ 22000 := by unfold c71LastInsertionDay at hd; omega
  simp [withDeletion, Schedule.adjustment, hn]

example : LastInsertion withDeletion c71LastInsertionDay := by
  apply lastInsertion_of_agreesThrough c71_lastInsertion withDeletion_prefix
  intro d hd
  by_cases he : d = 22000
  · subst d
    decide +kernel
  · simpa [withDeletion, Schedule.adjustment, he] using c71_lastInsertion.2 d hd

example : ¬ SameAdjustments withDeletion iersC71.schedule := by
  intro h
  have hzero := (sameAdjustments_c71_iff withDeletion).mp h |>.2 22000 (by decide +kernel)
  have hn : withDeletion.adjustment 22000 = -1 := by decide +kernel
  omega

noncomputable section

example : iersC72.taiMinusUTC? iersC72.endTAI = none := by
  simp [History.taiMinusUTC?, History.domain]

-- The same window and sharp edge give different interior readings.
private def linear : Ramp (2 : ℝ) := Ramp.linear (left := 0) (right := 4)
  (by norm_num) (by norm_num) (by norm_num)

private def smooth : Ramp (2 : ℝ) := smoothRamp (left := 0) (right := 4)
  (by norm_num) (by norm_num) (by norm_num)

example : linear.value 1 = 1 / 4 := by norm_num [linear, Ramp.linear, min_def, max_def]

example : smooth.value 1 < 1 / 4 := by
  have hratio : Real.exp (-(4 / 3 : ℝ)) = Real.exp (-4) * Real.exp (8 / 3) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have hlarge : 3 < Real.exp (8 / 3 : ℝ) := by
    linarith [Real.add_one_le_exp (8 / 3 : ℝ)]
  have hpos := Real.exp_pos (-4)
  have hn : 4 * Real.exp (-4) < Real.exp (-4) + Real.exp (-(4 / 3 : ℝ)) := by
    rw [hratio]
    nlinarith [mul_pos hpos (sub_pos.mpr hlarge)]
  change Real.smoothTransition ((1 - 0) / (4 - 0)) < 1 / 4
  norm_num [Real.smoothTransition, expNegInvGlue]
  rw [div_lt_div_iff₀ (add_pos hpos (Real.exp_pos _)) (by norm_num)]
  linarith

example : smooth.value 0 = 0 := smooth.before 0 le_rfl
example : smooth.value 4 = 1 := smooth.after 4 le_rfl

-- A history applies the core error law on its own support using the shared windows.
example (h : History) (before after : Int → ℝ)
    (hb : ∀ d, 0 ≤ before d) (ha : ∀ d, 0 ≤ after d)
    (hw : ∀ d, 0 < before d + after d)
    (hsep : ∀ d ∈ h.schedule.transitions, ∀ e ∈ h.schedule.transitions, d ≠ e →
      Disjoint (h.schedule.linearRamps before after hb ha hw d).window
        (h.schedule.linearRamps before after hb ha hw e).window) :
    (h.smear (smoothRamps h.schedule before after hb ha hw)).worstError h.sharp ≤ 1 :=
  h.schedule.smear_worstError_le_one _ hsep

end
end Silmaril.Numeric.LeapAdjustment
