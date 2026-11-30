module

public import Silmaril.Numeric.HistoricalLeapYear.Defs
import Silmaril.Numeric.Gregorian.Thms

public section

namespace Silmaril.Proofs.Numeric.HistoricalLeapYear.Azure2012

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.HistoricalLeapYear.Azure2012

private theorem successor_common {year : Int} (leap : isLeapYear year = true) :
    isLeapYear (year + 1) = false := by
  cases next : isLeapYear (year + 1)
  · rfl
  · have current := Int.emod_eq_zero_of_dvd ((isLeapYear_iff year).mp leap).1
    have successor := Int.emod_eq_zero_of_dvd ((isLeapYear_iff (year + 1)).mp next).1
    omega

private theorem month_length_of_ne_february {month : Nat} (nonFeb : month ≠ 2)
    (year next : Int) : daysInMonth year month = daysInMonth next month := by
  simp [daysInMonth_eq, nonFeb]

theorem expiryCandidate_invalid_iff {date : CivilDate} (valid : date.Valid) :
    ¬ (expiryCandidate date).Valid ↔ date.month = 2 ∧ date.day = 29 := by
  rcases date with ⟨year, month, day⟩
  change (¬ (⟨year + 1, month, day⟩ : CivilDate).Valid) ↔ month = 2 ∧ day = 29
  by_cases feb : month = 2
  · subst month
    cases leap : isLeapYear year with
    | false =>
      simp [CivilDate.Valid, daysInMonth_eq, leap] at valid
      cases next : isLeapYear (year + 1) <;>
        simp [CivilDate.Valid, daysInMonth_eq, next] <;> omega
    | true =>
      have next := successor_common leap
      simp [CivilDate.Valid, daysInMonth_eq, leap] at valid
      simp [CivilDate.Valid, daysInMonth_eq, next]
      omega
  · have nextValid : (⟨year + 1, month, day⟩ : CivilDate).Valid := by
      simpa only [CivilDate.Valid, month_length_of_ne_february feb (year + 1) year]
        using valid
    simp [nextValid, feb]

theorem expiryEpochDay?_eq_none_iff (date : CivilDate) :
    expiryEpochDay? date = none ↔
      ¬ (1 ≤ date.year ∧ date.year ≤ 9998 ∧ date.Valid) ∨
        (date.month = 2 ∧ date.day = 29) := by
  unfold expiryEpochDay?
  split
  · rename_i admitted
    simp [admitted, CivilDate.toEpochDay?_eq_none_iff, expiryCandidate_invalid_iff admitted.2.2]
  · simp_all

end Silmaril.Proofs.Numeric.HistoricalLeapYear.Azure2012
