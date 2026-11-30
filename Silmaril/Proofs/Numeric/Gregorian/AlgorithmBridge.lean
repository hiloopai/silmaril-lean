module

public import Silmaril.Numeric.Gregorian.Thms
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

/-! Proofs for `Silmaril.Numeric.Gregorian.AlgorithmBridge.Thms`. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.AlgorithmBridge

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.Internal (monthStart)

private theorem isLeapYear_shift400 (year k : Int) :
    isLeapYear (year + 400 * k) = isLeapYear year := by
  have four : (year + 400 * k) % 4 = year % 4 := by omega
  have hundred : (year + 400 * k) % 100 = year % 100 := by omega
  have fourHundred : (year + 400 * k) % 400 = year % 400 := by omega
  rw [Bool.eq_iff_iff]
  simp only [isLeapYear_iff, Int.dvd_iff_emod_eq_zero, four, hundred, fourHundred]

theorem valid_shift400_iff (date : CivilDate) (k : Int) :
    { date with year := date.year + 400 * k }.Valid ↔ date.Valid := by
  simp only [CivilDate.Valid, daysInMonth_eq, isLeapYear_shift400]

theorem toEpochDay?_shift400 (date : CivilDate) (k : Int) :
    { date with year := date.year + 400 * k }.toEpochDay? =
      date.toEpochDay?.map (fun day => day + 146097 * k) := by
  have shifted := valid_shift400_iff date k
  by_cases valid : date.Valid
  · simp only [CivilDate.toEpochDay?, ite_eq_left (shifted.mpr valid), ite_eq_left valid,
      yearStart_shift, isLeapYear_shift400, Option.map_some, Option.some.injEq]
    omega
  · simp only [CivilDate.toEpochDay?, ite_eq_right (mt shifted.mp valid), ite_eq_right valid,
      Option.map_none]

/-- The month formula gives the offset from March 1 and stays within a March year. -/
private theorem march_month (year : Int) (month : Nat) (lo : 1 ≤ month) (hi : month ≤ 12) :
    let start := (153 * ((month : Int) + (if month ≤ 2 then 9 else -3)) + 2) / 5
    monthStart (isLeapYear year) (month - 1) +
      (if month ≤ 2 then 306 else 306 - (daysInYear year : Int)) = start ∧
    0 ≤ start ∧ start + (daysInMonth year month : Int) ≤ 366 := by
  simp only [daysInYear, daysInMonth_eq, lo, hi, and_self, ite_true]
  generalize isLeapYear year = leap
  have months : month = 1 ∨ month = 2 ∨ month = 3 ∨ month = 4 ∨ month = 5 ∨ month = 6 ∨
      month = 7 ∨ month = 8 ∨ month = 9 ∨ month = 10 ∨ month = 11 ∨ month = 12 := by omega
  rcases months with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases leap <;> decide

private theorem march_year_decompose (year : Int) :
    365 * year + year / 4 - year / 100 + year / 400 =
      year / 400 * 146097 + 365 * (year % 400) + year % 400 / 4 - year % 400 / 100 := by
  have four : year / 4 = year % 400 / 4 + 100 * (year / 400) := by omega
  have hundred : year / 100 = year % 400 / 100 + 4 * (year / 400) := by omega
  omega

private theorem march_epochDay (date : CivilDate) (valid : date.Valid) :
    let marchYear := date.year - (if date.month ≤ 2 then 1 else 0)
    let marchMonth : Int := (date.month : Int) + (if date.month ≤ 2 then 9 else -3)
    let era := marchYear / 400
    let yearOfEra := marchYear % 400
    yearStart date.year + monthStart (isLeapYear date.year) (date.month - 1) + date.day - 1 =
      era * 146097 + 365 * yearOfEra + yearOfEra / 4 - yearOfEra / 100 +
        (153 * marchMonth + 2) / 5 + (date.day : Int) - 1 - 719468 := by
  dsimp only
  rw [← march_year_decompose]
  have monthOffset := (march_month date.year date.month valid.1 valid.2.1).1
  by_cases early : date.month ≤ 2
  · simp only [ite_eq_left early] at monthOffset
    simp only [ite_eq_left early, yearStart]
    omega
  · simp only [ite_eq_right early, Int.sub_zero] at monthOffset ⊢
    have step := yearStart_succ date.year
    have next : yearStart (date.year + 1) =
        365 * date.year + date.year / 4 - date.year / 100 + date.year / 400 - 719162 := by
      simp [yearStart]
    rw [next] at step
    omega

theorem toEpochDay?_eq_some_iff_march {date : CivilDate} {day : Int} :
    date.toEpochDay? = some day ↔
      date.Valid ∧ day =
        let marchYear := date.year - (if date.month ≤ 2 then 1 else 0)
        let marchMonth : Int := (date.month : Int) + (if date.month ≤ 2 then 9 else -3)
        let era := marchYear / 400
        let yearOfEra := marchYear % 400
        era * 146097 + 365 * yearOfEra + yearOfEra / 4 - yearOfEra / 100 +
          (153 * marchMonth + 2) / 5 + (date.day : Int) - 1 - 719468 := by
  dsimp only
  by_cases valid : date.Valid
  · rw [CivilDate.toEpochDay?, ite_eq_left valid, march_epochDay date valid, Option.some.injEq]
    exact ⟨fun h => ⟨valid, h.symm⟩, fun h => h.2.symm⟩
  · simp [CivilDate.toEpochDay?, valid]

theorem ofEpochDay_march_era (day : Int) :
    (let date := CivilDate.ofEpochDay day
     (date.year - (if date.month ≤ 2 then 1 else 0)) / 400) = (day + 719468) / 146097 := by
  let date := CivilDate.ofEpochDay day
  let marchYear := date.year - (if date.month ≤ 2 then 1 else 0)
  let yearOfEra := marchYear % 400
  let monthStart := (153 * ((date.month : Int) + (if date.month ≤ 2 then 9 else -3)) + 2) / 5
  obtain ⟨valid, epochDay⟩ := toEpochDay?_eq_some_iff_march.mp (CivilDate.toEpochDay?_ofEpochDay day)
  obtain ⟨_, monthStartNonneg, monthEndBound⟩ := march_month date.year date.month valid.1 valid.2.1
  change 0 ≤ monthStart at monthStartNonneg
  change monthStart + (daysInMonth date.year date.month : Int) ≤ 366 at monthEndBound
  have firstDay := valid.2.2.1
  have lastDay := valid.2.2.2
  change 1 ≤ date.day at firstDay
  change date.day ≤ daysInMonth date.year date.month at lastDay
  change day = marchYear / 400 * 146097 + 365 * yearOfEra + yearOfEra / 4 - yearOfEra / 100 +
    monthStart + (date.day : Int) - 1 - 719468 at epochDay
  have yearOfEraNonneg : 0 ≤ yearOfEra := Int.emod_nonneg _ (by decide)
  have yearOfEraBound : yearOfEra < 400 := Int.emod_lt_of_pos _ (by decide)
  change marchYear / 400 = (day + 719468) / 146097
  symm
  rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 146097)]
  constructor <;> omega

end Silmaril.Proofs.Numeric.Gregorian.AlgorithmBridge
