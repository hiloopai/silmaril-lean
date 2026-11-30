module

public import Silmaril.Numeric.Gregorian.DateConversionReferences.Defs
import Silmaril.Numeric.Gregorian.Thms
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

/-! March-based arithmetic for the mathematical conversions. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.DateConversionReferences

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.DateConversionReferences
open Silmaril.Numeric.Gregorian.DateConversionReferences.Internal (marchYear)

private def bump (date : CivilDate) : Int := if date.month ≤ 2 then 1 else 0

private def marchMonth (date : CivilDate) : Int := (date.month : Int) + 12 * bump date - 3

private def monthDay (month : Int) : Int := (153 * month + 2) / 5

private def marchDay (date : CivilDate) : Int := monthDay (marchMonth date) + date.day - 1

private def marchStart (year : Int) : Int := yearStart (year + 1) + 719162

private theorem marchStart_eq (year : Int) :
    marchStart year = 365 * year + year / 4 - year / 100 + year / 400 := by
  simp [marchStart, yearStart]

private theorem marchStart_strictMono : StrictMono marchStart := by
  apply strictMono_int_of_lt_succ
  intro year
  simp only [marchStart, yearStart_succ (year + 1), daysInYear]
  split <;> omega

private theorem month_cases {month : Nat} (lo : 1 ≤ month) (hi : month ≤ 12) :
    month = 1 ∨ month = 2 ∨ month = 3 ∨ month = 4 ∨ month = 5 ∨ month = 6 ∨
    month = 7 ∨ month = 8 ∨ month = 9 ∨ month = 10 ∨ month = 11 ∨ month = 12 := by omega

private theorem monthStart_table (leap : Bool) :
    (Internal.monthStart leap 0, Internal.monthStart leap 1, Internal.monthStart leap 2,
      Internal.monthStart leap 3, Internal.monthStart leap 4, Internal.monthStart leap 5,
      Internal.monthStart leap 6, Internal.monthStart leap 7, Internal.monthStart leap 8,
      Internal.monthStart leap 9, Internal.monthStart leap 10, Internal.monthStart leap 11) =
    if leap then (0, 31, 60, 91, 121, 152, 182, 213, 244, 274, 305, 335)
    else (0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334) := by
  cases leap <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] <;>
    repeat' constructor <;> decide

private theorem marchDate (date : CivilDate) (valid : date.Valid) :
    date.toEpochDay? = some (marchStart (marchYear date) + marchDay date - 719468) := by
  have months := month_cases valid.1 valid.2.1
  rcases date with ⟨year, month, day⟩
  simp only [CivilDate.toEpochDay?, ite_eq_left valid, Option.some.injEq, marchStart, marchYear,
    marchDay, marchMonth, bump, monthDay]
  rcases months with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only at h <;> subst month <;> simp
  all_goals
    try rw [yearStart_succ]
    try unfold daysInYear
    generalize isLeapYear year = leap
    have offsets := monthStart_table leap
    cases leap <;> simp at offsets <;> simp [offsets] <;> omega

private theorem marchDay_bounds (date : CivilDate) (valid : date.Valid) :
    0 ≤ marchDay date ∧ marchDay date < daysInYear (marchYear date + 1) := by
  obtain ⟨lo, hi, dayLo, dayHi⟩ := valid
  have months := month_cases lo hi
  rcases date with ⟨year, month, day⟩
  rw [daysInMonth_eq, ite_eq_left ⟨lo, hi⟩] at dayHi
  rcases months with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only at h <;> subst month <;>
    simp [marchDay, marchMonth, bump, monthDay, marchYear, daysInYear] at dayLo dayHi ⊢ <;>
    cases yearLeap : isLeapYear year <;> cases nextLeap : isLeapYear (year + 1) <;>
    simp_all <;> omega

private theorem boostMonth (date : CivilDate) (valid : date.Valid) :
    let m := marchMonth date
    let t := marchDay date
    (14 - (date.month : Int)) / 12 = bump date ∧
    m / 10 = bump date ∧ (5 * t + 2) / 153 = m := by
  obtain ⟨lo, hi, dayLo, dayHi⟩ := valid
  have months := month_cases lo hi
  rcases date with ⟨year, month, day⟩
  rw [daysInMonth_eq, ite_eq_left ⟨lo, hi⟩] at dayHi
  rcases months with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only at h <;> subst month <;>
    simp [marchDay, marchMonth, bump, monthDay] at dayLo dayHi ⊢ <;>
    (try split at dayHi) <;> omega

private theorem neriMonth (date : CivilDate) (valid : date.Valid) :
    let m := marchMonth date
    let t := marchDay date
    let n := 2141 * t + 197913
    (979 * (m + 3) - 2919) / 32 = monthDay m ∧
    (if t ≥ 306 then 1 else 0) = bump date ∧ n / 65536 = m + 3 ∧
    n % 65536 / 2141 = (date.day : Int) - 1 := by
  obtain ⟨lo, hi, dayLo, dayHi⟩ := valid
  have months := month_cases lo hi
  rcases date with ⟨year, month, day⟩
  rw [daysInMonth_eq, ite_eq_left ⟨lo, hi⟩] at dayHi
  rcases months with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only at h <;> subst month <;>
    simp [marchDay, marchMonth, bump, monthDay] at dayLo dayHi ⊢ <;>
    (try split at dayHi) <;> omega

private theorem marchStart_shift (year eras : Int) :
    marchStart (year + 400 * eras) = marchStart year + 146097 * eras := by
  unfold marchStart
  rw [show year + 400 * eras + 1 = year + 1 + 400 * eras by omega, yearStart_shift]
  omega

private theorem yearSplit (year : Int) (t : Int) (lo : 0 ≤ t)
    (hi : t < daysInYear (year + 1)) :
    let c := year / 100
    let z := year % 100
    let n := marchStart year + t
    let nc := n - (146097 * c) / 4
    (4 * n + 3) / 146097 = c ∧ (4 * n + 3) % 146097 / 4 = nc ∧
    (4 * nc + 3) / 1461 = z ∧ (4 * nc + 3) % 1461 / 4 = t ∧
    nc - (1461 * z) / 4 = t := by
  let c := year / 100
  let z := year % 100
  let n := marchStart year + t
  let nc := n - (146097 * c) / 4
  have yz : year = 100 * c + z := by dsimp [c, z]; omega
  have zBounds : 0 ≤ z ∧ z < 100 := by dsimp [z]; omega
  have splitStart : marchStart year = (146097 * c) / 4 + (1461 * z) / 4 := by
    rw [marchStart_eq]
    have div400 : year / 400 = c / 4 := by dsimp [c]; omega
    have div4 : year / 4 = 25 * c + z / 4 := by omega
    have century : (146097 * c) / 4 = 36524 * c + c / 4 := by omega
    have within : (1461 * z) / 4 = 365 * z + z / 4 := by omega
    change 365 * year + year / 4 - c + year / 400 = (146097 * c) / 4 + (1461 * z) / 4
    rw [div400, div4, century, within]
    omega
  have next : n < marchStart (year + 1) := by
    dsimp only [n, marchStart]
    rw [yearStart_succ (year + 1)]
    omega
  have centuryEnd : n < (146097 * (c + 1)) / 4 := by
    have h := marchStart_strictMono.monotone
      (show year + 1 ≤ 100 * (c + 1) by omega)
    have hEnd : marchStart (100 * (c + 1)) = (146097 * (c + 1)) / 4 := by
      rw [marchStart_eq]
      omega
    omega
  have yearEnd : nc < (1461 * (z + 1)) / 4 := by
    by_cases last : z = 99
    · dsimp only [nc]
      omega
    · have cNext : (year + 1) / 100 = c := by omega
      have div400 : (year + 1) / 400 = c / 4 := by omega
      have nextStart : marchStart (year + 1) = (146097 * c) / 4 + (1461 * (z + 1)) / 4 := by
        rw [marchStart_eq, cNext, div400]
        omega
      dsimp only [nc]
      omega
  have ncDef : nc = (1461 * z) / 4 + t := by dsimp only [nc, n]; omega
  have nLo : (146097 * c) / 4 ≤ n := by dsimp only [n]; omega
  have qc : (4 * n + 3) / 146097 = c := by
    rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 146097)]
    omega
  have qz : (4 * nc + 3) / 1461 = z := by
    rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 1461)]
    omega
  change (4 * n + 3) / 146097 = c ∧ (4 * n + 3) % 146097 / 4 = nc ∧
    (4 * nc + 3) / 1461 = z ∧ (4 * nc + 3) % 1461 / 4 = t ∧ nc - (1461 * z) / 4 = t
  refine ⟨qc, ?_, qz, ?_, by omega⟩
  · rw [Int.emod_def, qc]
    dsimp only [nc]
    omega
  · rw [Int.emod_def, qz]
    omega

private theorem shiftedDate {date : CivilDate} {day : Int} (valid : date.Valid)
    (encoded : date.toEpochDay? = some day) (eras : Int) :
    day + 719468 + 146097 * eras = marchStart (marchYear date + 400 * eras) + marchDay date := by
  have exactDay := Option.some.inj ((marchDate date valid).symm.trans encoded)
  rw [marchStart_shift]
  omega

private theorem shiftedYearLength (year eras : Int) :
    daysInYear (year + 400 * eras) = daysInYear year := by
  have a := yearStart_succ year
  have b := yearStart_succ (year + 400 * eras)
  rw [show year + 400 * eras + 1 = (year + 1) + 400 * eras by omega, yearStart_shift,
    yearStart_shift] at b
  omega

theorem boostJulianDay {date : CivilDate} (valid : date.Valid) :
    date.toEpochDay? = some (Boost.julianDay date - Boost.unixJulianDay) := by
  have a := (boostMonth date valid).1
  rw [marchDate date valid]
  simp only [Boost.julianDay, Boost.unixJulianDay, a, Option.some.injEq]
  have shifted := marchStart_shift (marchYear date) 12
  rw [marchStart_eq (marchYear date + 400 * 12)] at shifted
  change _ = _
  have y : date.year + 4800 - bump date = marchYear date + 400 * 12 := by
    change date.year + 4800 - bump date = date.year - bump date + 400 * 12
    omega
  rw [y]
  change marchStart (marchYear date) + (monthDay (marchMonth date) + ↑date.day - 1) - 719468 = _
  unfold monthDay marchMonth
  omega

theorem neriEncode {date : CivilDate} (valid : date.Valid) :
    date.toEpochDay? = some (NeriSchneider.encode date) := by
  have month := (neriMonth date valid).1
  rw [marchDate date valid]
  simp only [NeriSchneider.encode, NeriSchneider.yearShift, NeriSchneider.dayShift,
    Option.some.injEq]
  have shifted := marchStart_shift (marchYear date) 82
  rw [marchStart_eq (marchYear date + 400 * 82)] at shifted
  have y : date.year + 32800 - bump date = marchYear date + 400 * 82 := by
    change date.year + 32800 - bump date = date.year - bump date + 400 * 82
    omega
  have m : (date.month : Int) + 12 * bump date = marchMonth date + 3 := by
    unfold marchMonth; omega
  change _ = 1461 * (date.year + 32800 - bump date) / 4 -
    (date.year + 32800 - bump date) / 100 + (date.year + 32800 - bump date) / 100 / 4 +
    (979 * (↑date.month + 12 * bump date) - 2919) / 32 + ↑date.day - 1 - 12699422
  rw [y, m, month]
  have div400 (v : Int) : v / 100 / 4 = v / 400 := by omega
  have div4 (v : Int) : 1461 * v / 4 = 365 * v + v / 4 := by omega
  rw [div400, div4]
  unfold marchDay
  omega

private theorem boostInverse {date : CivilDate} {day : Int} (valid : date.Valid)
    (encoded : date.toEpochDay? = some day) : Boost.decode day = date := by
  let y := marchYear date + 400 * 12
  have shifted : day + Boost.unixJulianDay + 32044 = marchStart y + marchDay date := by
    have := shiftedDate valid encoded 12
    dsimp only [Boost.unixJulianDay, y] at *
    omega
  obtain ⟨lo, hi⟩ := marchDay_bounds date valid
  have len : daysInYear (y + 1) = daysInYear (marchYear date + 1) := by
    rw [show y + 1 = marchYear date + 1 + 400 * 12 by dsimp [y]; omega, shiftedYearLength]
  obtain ⟨cent, _, yr, _, yd⟩ := yearSplit y (marchDay date) lo (len ▸ hi)
  obtain ⟨_, mon, md⟩ := boostMonth date valid
  simp only [Boost.decode, shifted, cent, yr, yd, md, mon]
  apply CivilDate.ext
  · change 100 * (y / 100) + y % 100 - 4800 + bump date = date.year
    have hy : y = date.year - bump date + 4800 := rfl
    omega
  · have hm : marchMonth date + 3 - 12 * bump date = (date.month : Int) := by
      unfold marchMonth; omega
    rw [hm, Int.toNat_natCast]
  · have hd : marchDay date - monthDay (marchMonth date) + 1 = (date.day : Int) := by
      unfold marchDay; omega
    change (marchDay date - monthDay (marchMonth date) + 1).toNat = date.day
    rw [hd, Int.toNat_natCast]

private theorem neriInverse {date : CivilDate} {day : Int} (valid : date.Valid)
    (encoded : date.toEpochDay? = some day) : NeriSchneider.decode day = date := by
  let y := marchYear date + 400 * 82
  have shifted : day + NeriSchneider.dayShift = marchStart y + marchDay date := by
    have := shiftedDate valid encoded 82
    dsimp only [NeriSchneider.dayShift, y] at *
    omega
  obtain ⟨lo, hi⟩ := marchDay_bounds date valid
  have len : daysInYear (y + 1) = daysInYear (marchYear date + 1) := by
    rw [show y + 1 = marchYear date + 1 + 400 * 82 by dsimp [y]; omega, shiftedYearLength]
  obtain ⟨cent, centDay, yr, yd, _⟩ := yearSplit y (marchDay date) lo (len ▸ hi)
  obtain ⟨_, bumpEq, mon, md⟩ := neriMonth date valid
  simp only [NeriSchneider.decode, shifted, cent, centDay, yr, yd, bumpEq, mon, md]
  apply CivilDate.ext
  · change 100 * (y / 100) + y % 100 - 32800 + bump date = date.year
    have hy : y = date.year - bump date + 32800 := rfl
    omega
  · have hm : marchMonth date + 3 - 12 * bump date = (date.month : Int) := by
      unfold marchMonth; omega
    rw [hm, Int.toNat_natCast]
  · rw [Int.sub_add_cancel, Int.toNat_natCast]

theorem boostDecode (day : Int) : Boost.decode day = CivilDate.ofEpochDay day :=
  boostInverse (CivilDate.ofEpochDay_valid day) (CivilDate.toEpochDay?_ofEpochDay day)

theorem neriDecode (day : Int) : NeriSchneider.decode day = CivilDate.ofEpochDay day :=
  neriInverse (CivilDate.ofEpochDay_valid day) (CivilDate.toEpochDay?_ofEpochDay day)

theorem neriRange {date : CivilDate} (valid : date.Valid) :
    NeriSchneider.DateRange date ↔ NeriSchneider.EncodeDayRange (NeriSchneider.encode date) := by
  have eq := Option.some.inj ((marchDate date valid).symm.trans (neriEncode valid))
  obtain ⟨lo, hi⟩ := marchDay_bounds date valid
  have hNext := yearStart_succ (marchYear date + 1)
  have beforeNext : marchStart (marchYear date) + marchDay date < marchStart (marchYear date + 1) := by
    dsimp only [marchStart]
    omega
  have start : marchStart (-32800) = -11979954 := by decide
  have stop : marchStart 2906945 = 1061739859 := by decide
  unfold NeriSchneider.DateRange NeriSchneider.EncodeDayRange
  constructor
  · rintro ⟨lower, upper⟩
    have := marchStart_strictMono.monotone lower
    have := marchStart_strictMono.monotone (show marchYear date + 1 ≤ 2906945 by omega)
    omega
  · intro bounds
    constructor
    · by_contra h
      have := marchStart_strictMono.monotone (show marchYear date + 1 ≤ -32800 by omega)
      omega
    · by_contra h
      have := marchStart_strictMono.monotone (show 2906945 ≤ marchYear date by omega)
      omega

theorem boostRange (day : Int) : Boost.DayRange day ↔ Boost.DateRange (CivilDate.ofEpochDay day) := by
  have monotone : Monotone yearStart := by
    intro a b h
    have := marchStart_strictMono.monotone (show a - 1 ≤ b - 1 by omega)
    simp [marchStart] at this
    exact this
  obtain ⟨lo, hi⟩ := (CivilDate.ofEpochDay_year_eq_iff (year := (CivilDate.ofEpochDay day).year)).mp rfl
  have start : yearStart 1400 = -208188 := by decide
  have stop : yearStart 10000 = 2932897 := by decide
  unfold Boost.DateRange Boost.DayRange
  constructor
  · intro bounds
    constructor
    · by_contra h
      have := monotone (show (CivilDate.ofEpochDay day).year + 1 ≤ 1400 by omega)
      omega
    · by_contra h
      have := monotone (show 10000 ≤ (CivilDate.ofEpochDay day).year by omega)
      omega
  · rintro ⟨lower, upper⟩
    have := monotone lower
    have := monotone (show (CivilDate.ofEpochDay day).year + 1 ≤ 10000 by omega)
    omega

end Silmaril.Proofs.Numeric.Gregorian.DateConversionReferences
