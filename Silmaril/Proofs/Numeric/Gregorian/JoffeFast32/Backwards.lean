module

public import Silmaril.Numeric.Gregorian.JoffeFast32.Defs
import Silmaril.Numeric.Gregorian.AlgorithmBridge.Thms

/-! Calendar arithmetic for the reverse-day kernel shared by both v1 decoders. -/

namespace Silmaril.Proofs.Numeric.Gregorian.JoffeFast32

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.JoffeFast32
open Silmaril.Numeric.Gregorian.JoffeFast32.Internal

private def marchOrdinal (fields : MonthDay) : Int :=
  let month := (fields.month : Int) + (if fields.month ≤ 2 then 9 else -3)
  (153 * month + 2) / 5 + fields.day - 1

private def commonMonthLength (month : Nat) : Nat :=
  if month = 2 then 28
  else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then 30 else 31

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem monthCertificate (i : Fin 366) :
    let f := monthDay .arm64 (i.val : Int)
    monthDay .other (i.val : Int) = f ∧
      f.bump = (if f.month ≤ 2 then 1 else 0) ∧
      marchOrdinal f = 365 - i.val ∧
      (if (i.val : Int) = 0 then f = ⟨1, 2, 29⟩ else
        1 ≤ f.month ∧ f.month ≤ 12 ∧ 1 ≤ f.day ∧ f.day ≤ commonMonthLength f.month) := by
  revert i
  decide

private theorem fieldsExact (branch : Branch) {rem : Int} (h : 0 ≤ rem ∧ rem ≤ 365) :
    let f := monthDay branch rem
    f.bump = (if f.month ≤ 2 then 1 else 0) ∧
      marchOrdinal f = 365 - rem ∧
      (if rem = 0 then f = ⟨1, 2, 29⟩ else
        1 ≤ f.month ∧ f.month ≤ 12 ∧ 1 ≤ f.day ∧ f.day ≤ commonMonthLength f.month) := by
  let i : Fin 366 := ⟨rem.toNat, by omega⟩
  have hi : (i.val : Int) = rem := Int.toNat_of_nonneg h.1
  have cert := monthCertificate i
  dsimp only at cert
  rw [hi] at cert
  cases branch with
  | arm64 => exact cert.2
  | other => rw [cert.1]; exact cert.2

private theorem civilFieldsValid (year : Int) {month day : Nat}
    (h : 1 ≤ month ∧ month ≤ 12 ∧ 1 ≤ day ∧ day ≤ commonMonthLength month) :
    (⟨year, month, day⟩ : CivilDate).Valid := by
  obtain ⟨lo, hi, dlo, dhi⟩ := h
  refine ⟨lo, hi, dlo, ?_⟩
  change day ≤ daysInMonth year month
  rw [daysInMonth_eq, ite_eq_left ⟨lo, hi⟩]
  by_cases feb : month = 2
  · simp only [commonMonthLength, ite_eq_left feb] at dhi
    simp only [ite_eq_left feb]
    split <;> omega
  · simpa only [commonMonthLength, ite_eq_right feb] using dhi

/-- A backwards Gregorian era begins at February 29 of a multiple of 400.
    Adding the century within this era corrects the three missing leap days. -/
private theorem withinEra (branch : Branch) (rev : Int) (hr : 0 ≤ rev ∧ rev < 146097) :
    let century := 4 * rev / 146097
    let julian := rev + century
    let years := 4 * julian / 1461
    let rem := julian - years * 1461 / 4
    let fields := monthDay branch rem
    (⟨-1 - years + fields.bump, fields.month, fields.day⟩ : CivilDate) =
      CivilDate.ofEpochDay (-719469 - rev) := by
  dsimp only
  let century := 4 * rev / 146097
  let julian := rev + century
  let years := 4 * julian / 1461
  let rem := julian - years * 1461 / 4
  let fields := monthDay branch rem
  let date : CivilDate := ⟨-1 - years + fields.bump, fields.month, fields.day⟩
  change date = CivilDate.ofEpochDay (-719469 - rev)
  have hc : 0 ≤ century ∧ century ≤ 3 := by dsimp [century]; omega
  have hj : julian = rev + century := rfl
  have hq : years = 4 * julian / 1461 := rfl
  have hd : rem = julian - years * 1461 / 4 := rfl
  have splitCentury : century = 0 ∨ century = 1 ∨ century = 2 ∨ century = 3 := by omega
  have yearBounds : 0 ≤ years ∧ years < 400 ∧ years / 100 = century := by
    have hc' : century = 4 * rev / 146097 := rfl
    rcases splitCentury with h | h | h | h <;> omega
  have remBounds : 0 ≤ rem ∧ rem ≤ 365 := by omega
  obtain ⟨bump, ordinal, valid⟩ := fieldsExact branch remBounds
  have dateValid : date.Valid := by
    by_cases hz : rem = 0
    · rw [ite_eq_left hz] at valid
      change fields = ⟨1, 2, 29⟩ at valid
      have prodMod : (years * 1461) % 4 = years % 4 := by
        rw [show years * 1461 = years + (365 * years) * 4 by omega]
        simp
      have yearMod4 : years % 4 = 0 := by omega
      have leapYear : isLeapYear (-years) = true := by
        apply (isLeapYear_iff _).2
        refine ⟨⟨-(years / 4), by omega⟩, ?_⟩
        by_cases hy : years = 0
        · exact Or.inr ⟨0, by omega⟩
        · left
          rintro ⟨q, hq'⟩
          have hc' : century = 4 * rev / 146097 := rfl
          rcases splitCentury with h | h | h | h <;> omega
      change (⟨-1 - years + fields.bump, fields.month, fields.day⟩ : CivilDate).Valid
      rw [valid]
      change (⟨-1 - years + 1, 2, 29⟩ : CivilDate).Valid
      have yearEq : -1 - years + 1 = -years := by omega
      rw [yearEq]
      simp [CivilDate.Valid, daysInMonth_eq, leapYear]
    · exact civilFieldsValid _ ((ite_eq_right hz).mp valid)
  apply (CivilDate.ofEpochDay_eq_iff_march).2 ⟨dateValid, ?_⟩ |>.symm
  change -719469 - rev =
    let marchYear := -1 - years + fields.bump - (if fields.month ≤ 2 then 1 else 0)
    marchYear / 400 * 146097 + 365 * (marchYear % 400) +
      marchYear % 400 / 4 - marchYear % 400 / 100 +
      (153 * ((fields.month : Int) + (if fields.month ≤ 2 then 9 else -3)) + 2) / 5 +
      (fields.day : Int) - 1 - 719468
  dsimp only
  have marchYear : -1 - years + fields.bump - (if fields.month ≤ 2 then 1 else 0) =
      -1 - years := by
    change fields.bump = _ at bump
    rw [bump, Int.add_sub_cancel]
  rw [marchYear]
  change (153 * ((fields.month : Int) + (if fields.month ≤ 2 then 9 else -3)) + 2) / 5 +
      (fields.day : Int) - 1 = 365 - rem at ordinal
  have marchEra : (-1 - years) / 400 = -1 := by omega
  have marchYearOfEra : (-1 - years) % 400 = 399 - years := by omega
  have quarters : (399 - years) / 4 = 99 - years / 4 := by omega
  have centuries : (399 - years) / 100 = 3 - century := by omega
  have yearsDays : years * 1461 / 4 = 365 * years + years / 4 := by omega
  rw [marchEra, marchYearOfEra, quarters, centuries]
  omega

/-- Reduce to one backwards era and translate the result by main's 400-year law. -/
public theorem backwardsCalendar (branch : Branch) (era rev : Int) :
    let century := 4 * rev / 146097
    let julian := rev + century - century / 4
    let years := 4 * julian / 1461
    let fields := monthDay branch (julian - years * 1461 / 4)
    (⟨400 * era - 1 - years + fields.bump, fields.month, fields.day⟩ : CivilDate) =
      CivilDate.ofEpochDay (146097 * era - 719469 - rev) := by
  let q := rev / 146097
  let r := rev % 146097
  let c := 4 * r / 146097
  let j := r + c
  let y := 4 * j / 1461
  have hr' : 0 ≤ r ∧ r < 146097 := by dsimp [r]; omega
  have hc : 0 ≤ c ∧ c ≤ 3 := by dsimp [c]; omega
  have revEq : rev = 146097 * q + r := by dsimp [q, r]; omega
  have cEq : 4 * rev / 146097 = 4 * q + c := by
    have : c = 4 * r / 146097 := rfl
    omega
  have jEq : rev + (4 * q + c) - (4 * q + c) / 4 = 146100 * q + j := by
    have : j = r + c := rfl
    omega
  have yEq : 4 * (146100 * q + j) / 1461 = 400 * q + y := by
    have : y = 4 * j / 1461 := rfl
    omega
  have remEq : 146100 * q + j - (400 * q + y) * 1461 / 4 = j - y * 1461 / 4 := by omega
  have dayEq : 146097 * era - 719469 - rev = -719469 - r + 146097 * (era - q) := by omega
  dsimp only
  rw [cEq, jEq, yEq, remEq, dayEq, CivilDate.ofEpochDay_shift400]
  let f := monthDay branch (j - y * 1461 / 4)
  have cert : (⟨-1 - y + f.bump, f.month, f.day⟩ : CivilDate) =
      CivilDate.ofEpochDay (-719469 - r) := withinEra branch r hr'
  rw [← cert]
  congr 1
  change 400 * era - 1 - (400 * q + y) + f.bump = -1 - y + f.bump + 400 * (era - q)
  omega

end Silmaril.Proofs.Numeric.Gregorian.JoffeFast32
