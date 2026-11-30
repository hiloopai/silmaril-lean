module

public import Silmaril.Science.Astronomy.Ephemeris.Tables.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Science.Astronomy.Ephemeris.Tables

open Silmaril.Numeric Silmaril.Science.Astronomy.Ephemeris.Tables
open Silmaril.Science.Astronomy.Ephemeris.Tables.Maskelyne1767

theorem gregorianDay_eq_some_iff {lastPrintedDay : Nat} (label : JanuaryLabel lastPrintedDay)
    (year : Int) (day : DayIndex) :
    label.gregorianDay? year = some day ↔
      (⟨year, 1, label.day⟩ : Gregorian.CivilDate).toEpochDay? = some day ∧
        DayIndex.weekday day = label.weekday := by
  change ((⟨year, 1, label.day⟩ : Gregorian.CivilDate).toEpochDay?).bind
    (fun d => if DayIndex.weekday d = label.weekday then some d else none) = some day ↔ _
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨encoded, hEncoded, hWeekday⟩
    split at hWeekday
    · cases hWeekday
      exact ⟨hEncoded, by assumption⟩
    · contradiction
  · rintro ⟨hDate, hWeekday⟩
    exact ⟨day, hDate, ite_eq_left hWeekday⟩

theorem interpolate_error_le (interval : EquationInterval) (fraction : Set.Icc (0 : ℝ) 1)
    {earlier later earlierError laterError : ℝ}
    (hEarlier : |(interval.earlier.equationAddSeconds : ℝ) - earlier| ≤ earlierError)
    (hLater : |(interval.later.equationAddSeconds : ℝ) - later| ≤ laterError) :
    |interval.interpolate fraction - ((1 - fraction.val) * earlier + fraction.val * later)| ≤
      (1 - fraction.val) * earlierError + fraction.val * laterError := by
  have hAgrees : (interval.earlier.equationAddSeconds : ℝ) +
      (interval.differenceSeconds : ℝ) = (interval.later.equationAddSeconds : ℝ) := by
    exact_mod_cast interval.difference_agrees
  have hDiff : (interval.differenceSeconds : ℝ) =
      interval.later.equationAddSeconds - (interval.earlier.equationAddSeconds : ℝ) := by
    linarith
  have hWeights : 0 ≤ 1 - fraction.val := sub_nonneg.mpr fraction.property.2
  have hSplit :
      interval.interpolate fraction - ((1 - fraction.val) * earlier + fraction.val * later) =
        (1 - fraction.val) * ((interval.earlier.equationAddSeconds : ℝ) - earlier) +
          fraction.val * ((interval.later.equationAddSeconds : ℝ) - later) := by
    rw [EquationInterval.interpolate, hDiff]
    ring
  rw [hSplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hWeights, abs_of_nonneg fraction.property.1]
  exact add_le_add (mul_le_mul_of_nonneg_left hEarlier hWeights)
    (mul_le_mul_of_nonneg_left hLater fraction.property.1)

end Silmaril.Proofs.Science.Astronomy.Ephemeris.Tables
