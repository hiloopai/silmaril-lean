module

public import Silmaril.Numeric.BenJoffeFastDate64.Defs
import Silmaril.Numeric.Gregorian.Thms
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

public section

namespace Silmaril.Proofs.Numeric.BenJoffeFastDate64

open Silmaril.Numeric.BenJoffeFastDate64
open Silmaril.Numeric.Gregorian

private theorem marchStart_eq (year : Int) :
    marchYearStart year = yearStart (year + 1) - 306 := by
  simp only [marchYearStart, yearStart, Int.add_sub_cancel]
  omega

/-- All facts about the month table needed for encoding and decoding. -/
private theorem month_spec {date : CivilDate} (valid : date.Valid) :
    let janFeb := date.month ≤ 2
    let month := (date.month : Int) + (if janFeb then 12 else 0)
    let offset := marchMonthStart month + date.day - 1
    3 ≤ month ∧ month ≤ 14 ∧
    marchMonthStart month ≤ offset ∧ offset < marchMonthStart (month + 1) ∧
    0 ≤ offset ∧ offset ≤ 365 ∧
    (offset = 365 → isLeapYear date.year = true ∧ date.month = 2) := by
  obtain ⟨year, month, day⟩ := date
  obtain ⟨lo, hi, dayLo, dayHi⟩ := valid
  change 1 ≤ month at lo
  change month ≤ 12 at hi
  change 1 ≤ day at dayLo
  change day ≤ daysInMonth year month at dayHi
  rw [daysInMonth_eq] at dayHi
  have months : month = 1 ∨ month = 2 ∨ month = 3 ∨ month = 4 ∨ month = 5 ∨ month = 6 ∨
      month = 7 ∨ month = 8 ∨ month = 9 ∨ month = 10 ∨ month = 11 ∨ month = 12 := by omega
  rcases months with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    generalize isLeapYear year = leap at * <;> cases leap <;>
    simp (config := { decide := true }) [marchMonthStart] at dayHi ⊢ <;> omega

private theorem month_align (year : Int) (month : Nat) (lo : 1 ≤ month) (hi : month ≤ 12) :
    let leap := isLeapYear year
    if month ≤ 2 then
      Internal.monthStart leap (month - 1) = marchMonthStart ((month : Int) + 12) - 306
    else
      Internal.monthStart leap (month - 1) = marchMonthStart month + (if leap then 60 else 59) := by
  have months : month = 1 ∨ month = 2 ∨ month = 3 ∨ month = 4 ∨ month = 5 ∨ month = 6 ∨
      month = 7 ∨ month = 8 ∨ month = 9 ∨ month = 10 ∨ month = 11 ∨ month = 12 := by omega
  generalize isLeapYear year = leap
  rcases months with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases leap <;> rfl

theorem encode_eq {date : CivilDate} (valid : date.Valid) :
    date.toEpochDay? = some (encode date) := by
  have table := month_align date.year date.month valid.1 valid.2.1
  dsimp only at table
  simp only [CivilDate.toEpochDay?, ite_eq_left valid, encode, marchStart_eq]
  by_cases bump : date.month ≤ 2
  · simp only [ite_eq_left bump] at table ⊢
    rw [show date.year - 1 + 1 = date.year by omega, table]
    congr 1
    omega
  · simp only [ite_eq_right bump, Int.sub_zero, Int.add_zero] at table ⊢
    rw [yearStart_succ, table]
    unfold daysInYear
    cases isLeapYear date.year <;> simp <;> omega

set_option maxHeartbeats 1000000 in
/-- The exact century quotient of the reverse day. The reciprocal can round
down one on a 400-year boundary, where the Julian correction is unchanged. -/
theorem century_error (rev : Int) (lo : 0 ≤ rev) (hi : rev ≤ 1381054434006885) :
    let q := 4 * rev / 146097
    century rev = q ∨ (q % 4 = 0 ∧ century rev = q - 1) := by
  dsimp
  let q := 4 * rev / 146097
  let r := 4 * rev % 146097
  have qr : 4 * rev = 146097 * q + r := by
    dsimp [q, r]
    omega
  have rr : 0 ≤ r ∧ r < 146097 := by
    dsimp [r]
    omega
  have product : 146097 * (505054698555331 * rev) =
      18446744073709551616 * (146097 * q + r) - 13357 * rev := by omega
  change 505054698555331 * rev / 18446744073709551616 = q ∨
    q % 4 = 0 ∧ 505054698555331 * rev / 18446744073709551616 = q - 1
  have upper : 505054698555331 * rev < (q + 1) * 18446744073709551616 := by omega
  by_cases zero : r = 0
  · have boundary : q % 4 = 0 := by omega
    have lower : (q - 1) * 18446744073709551616 ≤ 505054698555331 * rev := by omega
    have low := Int.le_ediv_of_mul_le (by decide : 0 < (18446744073709551616 : Int)) lower
    have high := Int.ediv_lt_of_lt_mul (by decide : 0 < (18446744073709551616 : Int)) upper
    omega
  · have margin : 13357 * rev ≤ 18446744073709551616 * r := by
      by_cases one : r = 1
      · have previous : rev ≤ 1381054433860789 := by omega
        omega
      · omega
    have lower : q * 18446744073709551616 ≤ 505054698555331 * rev := by omega
    exact Or.inl ((Int.ediv_eq_iff_of_pos (by decide)).2 ⟨lower, by omega⟩)

private theorem julian_eq (rev t offset : Int) (lo : 0 ≤ rev)
    (hi : rev ≤ 1381054434006885) (part : 0 ≤ offset ∧ offset ≤ 365)
    (leap : offset = 365 → t % 4 = 0 ∧ (t % 100 ≠ 0 ∨ t % 400 = 0))
    (reverse : rev = 365 * t + t / 4 - t / 100 + t / 400 + 365 - offset) :
    julian rev = 365 * t + t / 4 + 365 - offset := by
  let q := t / 100
  let s := t % 100
  have qq : t / 400 = q / 4 := by
    unfold q
    rw [Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 100)]
    rfl
  have tail : rev = 36524 * q + q / 4 + (365 * s + s / 4 + 365 - offset) := by
    rw [reverse, qq]
    dsimp [q, s]
    omega
  have sb : 0 ≤ s ∧ s < 100 := by dsimp [s]; omega
  have qr : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  have cent : 4 * rev / 146097 = q := by
    have lower : 146097 * q ≤ 4 * rev := by
      by_cases h : offset = 365 ∧ s = 0
      · have qzero : q % 4 = 0 := by
          obtain ⟨_, h'⟩ := leap h.1
          dsimp [q, s] at *
          omega
        omega
      · omega
    have upper : 4 * rev < 146097 * (q + 1) := by omega
    omega
  unfold julian
  rcases century_error rev lo hi with h | ⟨h₁, h₂⟩
  · rw [cent] at h
    rw [h]
    rw [reverse, qq]
    dsimp [q]
    omega
  · rw [cent] at h₁ h₂
    rw [h₂]
    have same : rev - (q - 1) / 4 + (q - 1) = rev - q / 4 + q := by omega
    rw [same]
    rw [reverse, qq]
    dsimp [q]
    omega

/-- The ceiling reciprocal decodes the exact reverse year. -/
theorem year_quotient (jul t k : Int) (hj : 0 ≤ jul ∧ jul ≤ 1381100000000000)
    (hk : 0 ≤ k ∧ k ≤ 1460) (splitYear : 4 * jul = 1461 * t + k) :
    yearMultiplier * jul / radix = t := by
  change 50504432782230121 * jul / 18446744073709551616 = t
  rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 18446744073709551616)]
  have product : 1461 * (50504432782230121 * jul) =
      18446744073709551616 * (1461 * t + k) + 317 * jul := by omega
  exact ⟨by omega, by omega⟩

/-- After taking the low word, the remaining reciprocal error perturbs
the scaled year part by at most this profile's budget before rounding down. -/
theorem yearPart_error (profile : Profile) (jul t k : Int)
    (hj : 0 ≤ jul ∧ jul ≤ 1381100000000000)
    (hk : 0 ≤ k ∧ k ≤ 1460) (splitYear : 4 * jul = 1461 * t + k) :
    24451 * profile.scale * k < 1461 * (yearPart profile jul + 1) ∧
      1461 * yearPart profile jul ≤ 24451 * profile.scale * k + profile.yearPartBudget := by
  have q := year_quotient jul t k hj hk splitYear
  have product := Int.emod_add_mul_ediv (yearMultiplier * jul) radix
  rw [q] at product
  change 50504432782230121 * jul % 18446744073709551616 + 18446744073709551616 * t =
    50504432782230121 * jul at product
  have lowWord : 1461 * (50504432782230121 * jul % 18446744073709551616) =
      18446744073709551616 * k + 317 * jul := by omega
  change 24451 * profile.scale * k < 1461 * (24451 * profile.scale *
      (50504432782230121 * jul % 18446744073709551616) / 18446744073709551616 + 1) ∧
    1461 * (24451 * profile.scale * (50504432782230121 * jul % 18446744073709551616) /
      18446744073709551616) ≤ 24451 * profile.scale * k + profile.yearPartBudget
  generalize 50504432782230121 * jul % 18446744073709551616 = low at *
  cases profile <;> simp only [Profile.scale, Profile.yearPartBudget] <;>
    constructor <;> omega

set_option maxHeartbeats 2000000 in
/-- The month bins and the day bins have positive margins even at both
ends of the year-part error window. January/February use the same bins in
both profiles, with the other profile moving them down by exactly 12 bins. -/
private theorem month_bounds (profile : Profile) (m offset r part : Int)
    (hm : 3 ≤ m ∧ m ≤ 14)
    (start : marchMonthStart m ≤ offset) (next : offset < marchMonthStart (m + 1))
    (hr : 0 ≤ r ∧ r ≤ 3) (last : offset ≤ 365)
    (errLo : 24451 * profile.scale * (1460 - r - 4 * offset) < 1461 * (part + 1))
    (errHi : 1461 * part ≤ 24451 * profile.scale * (1460 - r - 4 * offset) +
      profile.yearPartBudget) :
    let n := (3 - r) * (16 * profile.scale) + 30556 * profile.scale - part
    let width := 2048 * profile.scale
    let rem := n - width * m
    let day := offset - marchMonthStart m
    width * m ≤ n ∧ n < width * (m + 1) ∧
      2140 * profile.scale * day < 32 * rem ∧
      32 * rem < 2140 * profile.scale * (day + 1) ∧
      (part < 3952 * profile.scale ↔ 12 < m) := by
  have months : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
      m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 := by omega
  cases profile <;>
    rcases months with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Profile.scale, Profile.yearPartBudget, marchMonthStart] at * <;>
    omega

/-- The rounded-down day reciprocal preserves the exact day bin. -/
theorem day_quotient (profile : Profile) (rem d : Int)
    (hr : 0 ≤ rem ∧ rem < 2048 * profile.scale)
    (lo : 2140 * profile.scale * d < 32 * rem)
    (hi : 32 * rem < 2140 * profile.scale * (d + 1)) :
    dayMultiplier profile * rem / radix = d := by
  change dayMultiplier profile * rem / 18446744073709551616 = d
  rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 18446744073709551616)]
  cases profile <;> simp [dayMultiplier, Profile.scale] at * <;>
    constructor <;> omega

private theorem reverse_eq (year offset : Int) :
    let t := yearShift - year
    dayShift - (marchYearStart year + offset) =
      365 * t + t / 4 - t / 100 + t / 400 + 365 - offset := by
  let t := yearShift - year
  have h4 : year / 4 + t / 4 = 472649826999 := by
    unfold t yearShift eras
    omega
  have h100 : year / 100 + t / 100 = 18905993079 := by
    unfold t yearShift eras
    omega
  have h400 : year / 400 + t / 400 = 4726498269 := by
    unfold t yearShift eras
    omega
  change dayShift - (marchYearStart year + offset) =
    365 * t + t / 4 - t / 100 + t / 400 + 365 - offset
  have ht : t = 1890599307999 - year := rfl
  simp only [dayShift, marchYearStart, eras]
  omega

private theorem leap_reverse {year t : Int} (leap : isLeapYear (year + 1) = true)
    (ht : t = yearShift - year) :
    t % 4 = 0 ∧ (t % 100 ≠ 0 ∨ t % 400 = 0) := by
  rw [isLeapYear_iff, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero,
    Int.dvd_iff_emod_eq_zero] at leap
  simp only [yearShift, eras] at ht
  omega

private theorem finish_eq (profile : Profile) (year m offset r part : Int)
    (hm : 3 ≤ m ∧ m ≤ 14)
    (start : marchMonthStart m ≤ offset) (next : offset < marchMonthStart (m + 1))
    (hr : 0 ≤ r ∧ r ≤ 3) (last : offset ≤ 365) (residue : year % 4 = 3 - r)
    (errLo : 24451 * profile.scale * (1460 - r - 4 * offset) < 1461 * (part + 1))
    (errHi : 1461 * part ≤ 24451 * profile.scale * (1460 - r - 4 * offset) +
      profile.yearPartBudget) :
    finish profile year part = ⟨year + (if 12 < m then 1 else 0),
      (if 12 < m then m - 12 else m).toNat, (offset - marchMonthStart m + 1).toNat⟩ := by
  let n := monthNumerator profile year part
  let width := 2048 * profile.scale
  let rem := n - width * m
  have wpos : 0 < width := by cases profile <;> decide
  have ⟨low, high, dayLow, dayHigh, bumpIff⟩ :=
    month_bounds profile m offset r part hm start next hr last errLo errHi
  simp only [← residue] at low high dayLow dayHigh
  change width * m ≤ n at low
  change n < width * (m + 1) at high
  change 2140 * profile.scale * (offset - marchMonthStart m) < 32 * rem at dayLow
  change 32 * rem < 2140 * profile.scale * (offset - marchMonthStart m + 1) at dayHigh
  rw [Int.mul_add, Int.mul_one] at high
  have hrem : 0 ≤ rem ∧ rem < width := by dsimp only [rem]; omega
  have q : n / width = m := by
    rw [Int.ediv_eq_iff_of_pos wpos, Int.mul_comm m width]
    exact ⟨low, high⟩
  have modEq : n % width = rem := by
    have split := Int.emod_add_mul_ediv n width
    rw [q] at split
    dsimp only [rem]
    omega
  have dayEq := day_quotient profile rem (offset - marchMonthStart m) hrem dayLow dayHigh
  change dayMultiplier profile * rem / radix = _ at dayEq
  unfold finish
  change (let n' := n - (if profile = .other ∧ part < 3952 * profile.scale
                        then 24576 * profile.scale else 0)
          let m' := n' / width
          let d := dayMultiplier profile * (n' % width) / radix
          let bump := if profile = .arm then 12 < m' else part < 3952 * profile.scale
          (⟨year + (if bump then 1 else 0),
            (if profile = .arm ∧ bump then m' - 12 else m').toNat, (d + 1).toNat⟩ : CivilDate)) = _
  dsimp only
  simp only [bumpIff]
  have shift : 24576 * profile.scale = width * 12 := by cases profile <;> rfl
  rw [shift]
  cases profile
  · simp only [reduceCtorEq, false_and, ite_false, Int.sub_zero,
      q, modEq, dayEq, ite_true, true_and]
  · by_cases bump : 12 < m
    · simp only [bump, and_self, ite_true, reduceCtorEq, false_and, ite_false]
      rw [Int.sub_mul_ediv_left _ _ (by omega : width ≠ 0), Int.sub_mul_emod_self_left, q, modEq, dayEq]
    · simp only [bump, and_false, ite_false, Int.sub_zero, reduceCtorEq,
        q, modEq, dayEq]

theorem julian_bounds (rev : Int) (hrev : 0 ≤ rev ∧ rev ≤ 1381054434006885) :
    0 ≤ julian rev ∧ julian rev ≤ 1381100000000000 := by
  have hlo : 0 ≤ century rev := by
    change 0 ≤ 505054698555331 * rev / 18446744073709551616
    apply Int.le_ediv_of_mul_le (by decide)
    omega
  rcases century_error rev hrev.1 hrev.2 with h | ⟨_, h⟩ <;>
    unfold julian <;> rw [h] <;> omega

theorem decode_encode (profile : Profile) {date : CivilDate}
    (valid : date.Valid) (bounds : InRange (encode date)) :
    decode profile (encode date) = date := by
  let janFeb := date.month ≤ 2
  let year := date.year - (if janFeb then 1 else 0)
  let month := (date.month : Int) + (if janFeb then 12 else 0)
  let offset := marchMonthStart month + date.day - 1
  let t := yearShift - year
  let rev := dayShift - encode date
  let jul := julian rev
  let r := t % 4
  let k := 1460 - r - 4 * offset
  obtain ⟨mLo, mHi, start, next, oLo, oHi, last⟩ := month_spec valid
  change 3 ≤ month at mLo
  change month ≤ 14 at mHi
  change marchMonthStart month ≤ offset at start
  change offset < marchMonthStart (month + 1) at next
  change 0 ≤ offset at oLo
  change offset ≤ 365 at oHi
  change offset = 365 → isLeapYear date.year = true ∧ date.month = 2 at last
  have leap : offset = 365 → t % 4 = 0 ∧ (t % 100 ≠ 0 ∨ t % 400 = 0) := by
    intro h
    obtain ⟨leap, feb⟩ := last h
    have yearEq : year + 1 = date.year := by
      dsimp only [year, janFeb]
      rw [ite_eq_left (by omega : date.month ≤ 2)]
      omega
    exact leap_reverse (yearEq ▸ leap) rfl
  have revEq : rev = 365 * t + t / 4 - t / 100 + t / 400 + 365 - offset := by
    have rearrange : encode date = marchYearStart year + offset := by
      dsimp only [encode, offset, year, month, janFeb]
      omega
    unfold rev
    rw [rearrange]
    exact reverse_eq year offset
  have reverseBounds : 0 ≤ rev ∧ rev ≤ 1381054434006885 := by
    change -690527216974164 ≤ encode date ∧ encode date ≤ 690527217032721 at bounds
    change 0 ≤ 690527217032721 - encode date ∧ 690527217032721 - encode date ≤ 1381054434006885
    omega
  have julEq := julian_eq rev t offset reverseBounds.1 reverseBounds.2 ⟨oLo, oHi⟩ leap revEq
  have partBounds : 0 ≤ k ∧ k ≤ 1460 := by
    by_cases h : offset = 365
    · have zero : r = 0 := (leap h).1
      dsimp only [k]
      omega
    · dsimp only [k, r]
      omega
  have splitYear : 4 * jul = 1461 * t + k := by
    dsimp only [jul, k, r]
    rw [julEq]
    omega
  have julBounds := julian_bounds rev reverseBounds
  have yearQ := year_quotient jul t k julBounds partBounds splitYear
  have ⟨errLo, errHi⟩ := yearPart_error profile jul t k julBounds partBounds splitYear
  have residue : year % 4 = 3 - r := by
    change year % 4 = 3 - (1890599307999 - year) % 4
    omega
  have hr : 0 ≤ r ∧ r ≤ 3 := by dsimp only [r]; omega
  have yearEq : yearShift - t = year := by dsimp only [t]; omega
  change finish profile (yearShift - yearMultiplier * jul / radix) (yearPart profile jul) = date
  rw [yearQ, yearEq, finish_eq profile year month offset r _ ⟨mLo, mHi⟩ start next hr oHi
    residue errLo errHi]
  have bump : (12 < month) ↔ date.month ≤ 2 := by
    dsimp only [month, janFeb]
    have lo := valid.1
    have hi := valid.2.1
    split <;> omega
  simp only [bump]
  apply CivilDate.ext
  · dsimp only [year, janFeb]
    split <;> omega
  · dsimp only [month, janFeb]
    split <;> omega
  · dsimp only [offset]
    omega

theorem decode_eq (profile : Profile) {day : Int} (bounds : InRange day) :
    decode profile day = CivilDate.ofEpochDay day := by
  have valid := CivilDate.ofEpochDay_valid day
  have h := Option.some.inj ((encode_eq valid).symm.trans (CivilDate.toEpochDay?_ofEpochDay day))
  rw [← h] at bounds ⊢
  exact (decode_encode profile valid bounds).trans (congrArg CivilDate.ofEpochDay h.symm)

end Silmaril.Proofs.Numeric.BenJoffeFastDate64
