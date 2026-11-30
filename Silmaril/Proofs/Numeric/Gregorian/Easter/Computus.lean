module

public import Silmaril.Numeric.Gregorian.Easter.Defs
import Silmaril.Numeric.DayIndex.Thms
import Silmaril.Numeric.Gregorian.AlgorithmBridge.Thms

/-! Proofs of the specification and its civil and weekday observations. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.Easter

open Silmaril.Numeric
open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.Easter

theorem fullMoonOffset_bounds (year : Int) : -1 ≤ fullMoonOffset year ∧ fullMoonOffset year ≤ 27 := by
  unfold fullMoonOffset
  dsimp only
  have h : 0 ≤ epact year ∧ epact year < 30 := by unfold epact; dsimp only; omega
  split <;> omega

theorem offset_bounds (year : Int) : 0 ≤ offset year ∧ offset year ≤ 34 := by
  have := fullMoonOffset_bounds year
  unfold offset
  dsimp only
  omega

theorem dateOfOffset_valid (year days : Int) (lo : 0 ≤ days) (hi : days ≤ 34) :
    (dateOfOffset year days).Valid := by
  unfold dateOfOffset
  split <;> simp [CivilDate.Valid, daysInMonth_eq] <;> omega

theorem dateOfOffset_toEpochDay (year days : Int) (lo : 0 ≤ days) (hi : days ≤ 34) :
    (dateOfOffset year days).toEpochDay? = some (march22 year + days) := by
  have valid := dateOfOffset_valid year days lo hi
  rw [CivilDate.toEpochDay?_eq_some_iff_march]
  refine ⟨valid, ?_⟩
  unfold dateOfOffset march22
  split <;> dsimp <;> omega

theorem weekday_dayIndex (year : Int) : (dayIndex year).weekday = 7 := by
  unfold dayIndex march22 offset marchYear DayIndex.weekday DayIndex
  dsimp only
  omega

theorem offset_period (year periods : Int) :
    offset (year + 5700000 * periods) = offset year := by
  have moon : fullMoonOffset (year + 5700000 * periods) = fullMoonOffset year := by
    have metonic : (year + 5700000 * periods) % 19 = year % 19 := by omega
    have phase : epact (year + 5700000 * periods) = epact year := by
      unfold epact
      dsimp only
      rw [metonic]
      have solar : 3 * ((year + 5700000 * periods) / 100 + 1) / 4 =
          3 * (year / 100 + 1) / 4 + 42750 * periods := by omega
      have lunar : (5 + 8 * ((year + 5700000 * periods) / 100 + 1)) / 25 =
          (5 + 8 * (year / 100 + 1)) / 25 + 18240 * periods := by omega
      rw [solar, lunar]
      omega
    unfold fullMoonOffset
    rw [phase, metonic]
  have weekday : marchYear (year + 5700000 * periods) = marchYear year + 7082250 * periods := by
    unfold marchYear
    omega
  unfold offset
  rw [moon, weekday]
  dsimp only
  omega

end Silmaril.Proofs.Numeric.Gregorian.Easter
