module

public import Silmaril.Numeric.Gregorian.Joffe.Defs
import Silmaril.Numeric.Gregorian.AlgorithmBridge.Thms

/-! Integer proofs for the Julian Map, bucket transport, and shared inverse. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.Joffe

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.Joffe
open Silmaril.Numeric.Gregorian.Joffe.Internal

private def bump (date : CivilDate) : Int := if date.month ≤ 2 then 1 else 0

private def marchMonth (date : CivilDate) : Int := date.month + 12 * bump date

private def monthStart (date : CivilDate) : Int := (153 * (marchMonth date - 3) + 2) / 5

private def ordinal (date : CivilDate) : Int := monthStart date + date.day - 1

private def marchYearStart (y : Int) : Int := 365 * y + y / 4 - y / 100 + y / 400

private theorem march_encoding {date : CivilDate} {day : Int} (h : date.toEpochDay? = some day) :
    day + 719468 = marchYearStart (date.year - bump date) + ordinal date := by
  have coord := (CivilDate.toEpochDay?_eq_some_iff_march.mp h).2
  dsimp only at coord
  have month : (date.month : Int) + (if date.month ≤ 2 then 9 else -3) = marchMonth date - 3 := by
    unfold marchMonth bump
    split <;> omega
  rw [month] at coord
  change day = (date.year - bump date) / 400 * 146097 +
    365 * ((date.year - bump date) % 400) + (date.year - bump date) % 400 / 4 -
      (date.year - bump date) % 400 / 100 + monthStart date + date.day - 1 - 719468 at coord
  let y := date.year - bump date
  have four : y / 4 = (y % 400) / 4 + 100 * (y / 400) := by omega
  have hundred : y / 100 = (y % 400) / 100 + 4 * (y / 400) := by omega
  change day + 719468 = marchYearStart y + ordinal date
  unfold marchYearStart ordinal
  omega

-- The twelve month intervals certify the affine quotient and remainder.
private theorem month_fields (date : CivilDate) (valid : date.Valid) :
    let r := ordinal date
    let n := 2141 * r + 197913
    0 ≤ r ∧ r ≤ 365 ∧
      (r = 365 → date.month = 2 ∧ isLeapYear date.year = true) ∧
      (r ≥ 306 ↔ date.month ≤ 2) ∧
      n / 65536 = marchMonth date ∧ n % 65536 / 2141 + 1 = (date.day : Int) := by
  rcases date with ⟨year, month, day⟩
  obtain ⟨lo, hi, first, last⟩ := valid
  change 1 ≤ month at lo
  change month ≤ 12 at hi
  simp only [daysInMonth_eq, lo, hi, and_self, ite_true] at last
  change 1 ≤ day at first
  have months : month = 1 ∨ month = 2 ∨ month = 3 ∨ month = 4 ∨ month = 5 ∨ month = 6 ∨
      month = 7 ∨ month = 8 ∨ month = 9 ∨ month = 10 ∨ month = 11 ∨ month = 12 := by omega
  cases leap : isLeapYear year <;>
    rcases months with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ordinal, monthStart, marchMonth, bump, leap] at last ⊢ <;> omega

-- A century boundary skips the Julian leap day unless it ends the era.
private theorem march_quarters (date : CivilDate) (valid : date.Valid) :
    let y := date.year - bump date
    let r := ordinal date
    let n := marchYearStart y + r
    let q := 4 * n + 3
    let c := q / 146097
    let j := q - 4 * (c / 4) + 4 * c
    j / 1461 = y ∧ j % 1461 / 4 = r := by
  let y := date.year - bump date
  let r := ordinal date
  let q := 4 * (marchYearStart y + r) + 3
  obtain ⟨rlo, rhi, last, _, _, _⟩ := month_fields date valid
  have leapYear : r = 365 → y % 4 = 3 ∧ ((y / 100) % 4 = 3 ∨ y % 100 ≠ 99) := by
    intro hr
    obtain ⟨feb, leap⟩ := last hr
    have hy : date.year = y + 1 := by dsimp [y, bump]; simp [feb]
    rw [isLeapYear_iff, hy] at leap
    simp only [Int.dvd_iff_emod_eq_zero] at leap
    omega
  have qdecomp : q = 146097 * (y / 100) - (y / 100) % 4 +
      1461 * (y % 100) - y % 4 + 4 * r + 3 := by
    have h₁ : y / 4 = 25 * (y / 100) + (y % 100) / 4 := by omega
    have h₂ : y / 400 = (y / 100) / 4 := by omega
    dsimp [q, marchYearStart]
    omega
  have hc : q / 146097 = y / 100 := by
    rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 146097)]
    have h₀ : y % 100 = 0 → y % 4 = 0 := by omega
    constructor
    · by_cases h : y % 100 = 0
      · have h₁ := h₀ h
        omega
      · omega
    · by_cases h : r = 365
      · obtain ⟨four, century⟩ := leapYear h
        omega
      · have four : y % 100 = 99 → y % 4 = 3 := by omega
        omega
  let j := q - 4 * (q / 146097 / 4) + 4 * (q / 146097)
  have hj : j = 1461 * y + (4 * r + 3 - y % 4) := by
    dsimp [j]
    rw [hc, qdecomp]
    omega
  have residual : 0 ≤ 4 * r + 3 - y % 4 ∧ 4 * r + 3 - y % 4 < 1461 := by
    by_cases h : r = 365
    · have four := (leapYear h).1
      omega
    · omega
  change j / 1461 = y ∧ j % 1461 / 4 = r
  rw [hj]
  constructor
  · rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 1461)]
    omega
  · rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt residual.1 residual.2]
    omega

private theorem julianMap_fields (n : Int) :
    let date := CivilDate.ofEpochDay (n - 719468)
    julianMap (4 * n + 3) =
      ⟨date.year - bump date, bump date, date.month, date.day⟩ := by
  let date := CivilDate.ofEpochDay (n - 719468)
  have valid := CivilDate.ofEpochDay_valid (n - 719468)
  have hn := march_encoding (CivilDate.toEpochDay?_ofEpochDay (n - 719468))
  change n - 719468 + 719468 = marchYearStart (date.year - bump date) + ordinal date at hn
  have quarters := march_quarters date valid
  dsimp only at quarters
  rw [← show n = marchYearStart (date.year - bump date) + ordinal date by omega] at quarters
  obtain ⟨hyear, hord⟩ := quarters
  obtain ⟨_, _, _, early, hm, hd⟩ := month_fields date valid
  change julianMap (4 * n + 3) = ⟨date.year - bump date, bump date, date.month, date.day⟩
  unfold julianMap
  dsimp only
  rw [hyear, hord, hm, hd]
  by_cases janFeb : date.month ≤ 2
  · simp [early.mpr janFeb, marchMonth, bump, janFeb]
  · have late : ¬ ordinal date ≥ 306 := mt early.mp janFeb
    simp [late, marchMonth, bump, janFeb]

theorem article1_eq (day : Int) : article1 day = CivilDate.ofEpochDay day := by
  unfold article1
  rw [julianMap_fields]
  have coord : day + 12699422 - 719468 = day + 146097 * 82 := by omega
  rw [coord, CivilDate.ofEpochDay_shift400]
  apply CivilDate.ext <;> simp [bump]
  omega

theorem bucket_bounds (day : Int) (lo : -2147483648 ≤ day) (hi : day ≤ 2147483647) :
    let u := day + 2147483648
    let b := u / 1048576
    let r := u % 1048576
    u = b * 1048576 + r ∧ 0 ≤ b ∧ b ≤ 4095 ∧ 0 ≤ r ∧ r < 1048576 ∧
      u - 1022679 * b = b * 25897 + r ∧
      0 ≤ u - 1022679 * b ∧ u - 1022679 * b ≤ 107096790 := by
  dsimp only
  omega

theorem article2_eq (day : Int) : article2 day = CivilDate.ofEpochDay day := by
  let u := day + 2147483648
  let b := u / 1048576
  let n := u - 1022679 * b + 131235
  have normalized : (u - 1022679 * b) * 4 + 524943 = 4 * n + 3 := by dsimp [n]; omega
  have transport : day = n - 719468 + 146097 * (7 * b - 14695) := by dsimp [n, u]; omega
  change (let f := julianMap (4 * (u - 1022679 * b) + 524943)
          ⟨f.years + 2800 * b + f.bump - 5878000, f.month.toNat, f.day.toNat⟩) =
    CivilDate.ofEpochDay day
  rw [Int.mul_comm 4, normalized, julianMap_fields, transport, CivilDate.ofEpochDay_shift400]
  simp
  omega

private theorem inverse_month (date : CivilDate) (valid : date.Valid) :
    (979 * (date.month : Int) + (if date.month ≤ 2 then 8829 else -2919)) / 32 = monthStart date := by
  have lo : 1 ≤ date.month := valid.1
  have hi : date.month ≤ 12 := valid.2.1
  have months : date.month = 1 ∨ date.month = 2 ∨ date.month = 3 ∨ date.month = 4 ∨
      date.month = 5 ∨ date.month = 6 ∨ date.month = 7 ∨ date.month = 8 ∨ date.month = 9 ∨
      date.month = 10 ∨ date.month = 11 ∨ date.month = 12 := by omega
  rcases months with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [monthStart, marchMonth, bump, h]

theorem encode_eq {date : CivilDate} {day : Int} (h : date.toEpochDay? = some day) :
    encode date = day := by
  have valid := (CivilDate.toEpochDay?_eq_some_iff_march.mp h).1
  have coord := march_encoding h
  unfold encode
  dsimp only
  rw [inverse_month date valid]
  rw [show date.year + 5880000 - (if date.month ≤ 2 then 1 else 0) =
    date.year - bump date + 5880000 by unfold bump; omega]
  change (date.year - bump date + 5880000) * 365 + (date.year - bump date + 5880000) / 4 -
      (date.year - bump date + 5880000) / 100 + (date.year - bump date + 5880000) / 100 / 4 +
      monthStart date + date.day - 2148345369 = day
  unfold marchYearStart ordinal at coord
  omega

end Silmaril.Proofs.Numeric.Gregorian.Joffe
