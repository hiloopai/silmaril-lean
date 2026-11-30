module

public import Silmaril.Numeric.Gregorian.BoostPadding.Defs
import Silmaril.Numeric.Gregorian.DateConversionReferences.Thms
import Silmaril.Numeric.Gregorian.Thms

/-! Integer promotions, unsigned short narrowing and normalized inverse observations. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.BoostPadding

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.BoostPadding
open Silmaril.Numeric.Gregorian.BoostPadding.Internal
open Silmaril.Numeric.Gregorian.DateConversionReferences
open Silmaril.Numeric.Gregorian.DateConversionReferences.Internal (unsigned)

private theorem inverseResidue (sum correction adjustment : Int) :
    signed32 (u32 (sum - correction) - adjustment) =
      signed32 (sum - (correction + adjustment)) := by
  unfold signed32
  change Int.bmod ((sum - correction) % (4294967296 : Nat) - adjustment) 4294967296 = _
  rw [Int.emod_sub_bmod]
  congr 1
  omega

theorem inverseLongWidth (sum : Int) :
    signed32 (unsigned 32 sum) = signed32 sum ∧ signed32 (unsigned 64 sum) = signed32 sum := by
  constructor
  · exact Int.emod_bmod sum 4294967296
  · change (sum % 18446744073709551616).bmod 4294967296 = sum.bmod 4294967296
    have congruent : (sum % 18446744073709551616) % (4294967296 : Nat) =
        sum % (4294967296 : Nat) := by omega
    rw [← Int.emod_bmod (sum % 18446744073709551616) 4294967296, congruent, Int.emod_bmod]

theorem encodeWords_eq (year : Int32) (month day : UInt32) :
    encodeWord1 year month day = encodeWord2 year month day := by
  simp only [encodeWord1, encodeWord2, inverseWord, inverseResidue,
    show (1 : Int) + 2472632 = 32045 + 2440588 by decide]

theorem encodeWord1_overflow_iff (year : Int32) (month day : UInt32) :
    encodeWord1 year month day = none ↔
      2147483648 ≤ year.toInt + 4800 ∨
      year.toInt + 4800 - inverseMonthCarry month < -2147483648 := by
  by_cases h : inverseSignedRange year.toInt (inverseMonthCarry month)
  · simp only [encodeWord1, inverseWord, ite_eq_left h, reduceCtorEq, false_iff]
    obtain ⟨hi, lo⟩ := h
    omega
  · simp only [encodeWord1, inverseWord, ite_eq_right h, true_iff]
    unfold inverseSignedRange at h
    omega

private theorem yearDays_strictMono : StrictMono yearDays := by
  apply strictMono_int_of_lt_succ
  intro y
  unfold yearDays
  omega

private theorem inverseParts {date : CivilDate} (valid : date.Valid) :
    let a := (14 - (date.month : Int)) / 12
    let m := (date.month : Int) + 12 * a - 3
    let t := (153 * m + 2) / 5 + date.day - 1
    0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ m ∧ m ≤ 11 ∧ 0 ≤ t ∧ t ≤ 365 := by
  obtain ⟨lo, hi, dlo, dhi⟩ := valid
  rw [daysInMonth_eq, ite_eq_left ⟨lo, hi⟩] at dhi
  let a := (14 - (date.month : Int)) / 12
  let m := (date.month : Int) + 12 * a - 3
  have ha : 0 ≤ a ∧ a ≤ 1 := by dsimp only [a]; omega
  have hm : 0 ≤ m ∧ m ≤ 11 := by dsimp only [m, a]; omega
  refine ⟨ha.1, ha.2, hm.1, hm.2, by omega, ?_⟩
  by_cases feb : date.month = 2
  · simp only [ite_eq_left feb] at dhi
    have dayBound : date.day ≤ 29 := by split at dhi <;> omega
    have hm11 : m = 11 := by simp [m, a, feb]
    omega
  · simp only [ite_eq_right feb] at dhi
    have dayBound : date.day ≤ 31 := by split at dhi <;> omega
    have hm10 : m ≤ 10 := by dsimp only [m, a]; omega
    omega

private theorem encode_eq_shift {date : CivilDate} :
    let a := (14 - (date.month : Int)) / 12
    let m := (date.month : Int) + 12 * a - 3
    let y := date.year + 4800 - a
    let t := (153 * m + 2) / 5 + date.day - 1
    encode date = yearDays y + t - 2472632 := by
  simp only [encode, Boost.julianDay, Boost.unixJulianDay, yearDays]
  omega

theorem dateRange_iff {date : CivilDate} {epochDay : Int} (h : date.toEpochDay? = some epochDay) :
    DateRange date ↔ -2472632 ≤ epochDay ∧ epochDay ≤ 21463899 := by
  have valid : date.Valid := by
    by_contra hn
    simp [CivilDate.toEpochDay?, hn] at h
  let a := (14 - (date.month : Int)) / 12
  let m := (date.month : Int) + 12 * a - 3
  let y := date.year + 4800 - a
  let t := (153 * m + 2) / 5 + date.day - 1
  obtain ⟨_, _, _, _, tLo, tHi⟩ := inverseParts valid
  have exactDay : epochDay = yearDays y + t - 2472632 :=
    (Option.some.inj (h.symm.trans (Boost.julianDay_exact valid))).trans encode_eq_shift
  have start : yearDays 0 = 0 := by decide
  have prev : yearDays (-1) = -366 := by decide
  have last : yearDays 65535 = 23936166 := by decide
  have stop : yearDays 65536 = 23936532 := by decide
  change (0 ≤ y ∧ y < 65536) ↔ _
  constructor
  · intro range
    have lower := yearDays_strictMono.monotone range.1
    have upper := yearDays_strictMono.monotone (show y ≤ 65535 by omega)
    omega
  · intro range
    constructor
    · apply Int.le_of_not_gt
      intro lo
      have lower := yearDays_strictMono.monotone (show y ≤ -1 by omega)
      omega
    · apply Int.lt_of_not_ge
      intro hi
      have upper := yearDays_strictMono.monotone hi
      omega

theorem encodeWord1_iff (year : Int32) (month day : UInt32) {epochDay : Int}
    (h : (⟨year.toInt, month.toNat, day.toNat⟩ : CivilDate).toEpochDay? = some epochDay) :
    encodeWord1 year month day = some epochDay ↔ DateRange ⟨year.toInt, month.toNat, day.toNat⟩ := by
  let date : CivilDate := ⟨year.toInt, month.toNat, day.toNat⟩
  have valid : date.Valid := by
    by_contra hn
    change date.toEpochDay? = some epochDay at h
    simp [CivilDate.toEpochDay?, hn] at h
  let a := (14 - (date.month : Int)) / 12
  let m := (date.month : Int) + 12 * a - 3
  let y := date.year + 4800 - a
  let t := (153 * m + 2) / 5 + date.day - 1
  obtain ⟨alo, ahi, mlo, mhi, tlo, thi⟩ := inverseParts valid
  have monthLo := valid.1
  have monthHi := valid.2.1
  have aWord : inverseMonthCarry month = a := by
    change ((14 - (date.month : Int)) % 4294967296 / 12) % 65536 = a
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ 14 - (date.month : Int))
      (by omega : 14 - (date.month : Int) < 4294967296)]
    exact Int.emod_eq_of_lt alo (by omega)
  have mWord : unsigned 16 (u32 m) = m := by
    change (m % 4294967296) % 65536 = m
    rw [Int.emod_eq_of_lt mlo (by omega : m < 4294967296)]
    exact Int.emod_eq_of_lt mlo (by omega)
  have exactDay : epochDay = yearDays y + t - 2472632 :=
    (Option.some.inj (h.symm.trans (Boost.julianDay_exact valid))).trans encode_eq_shift
  have biasLo : -2147483648 ≤ y := by
    have := year.le_toInt
    change -2147483648 ≤ year.toInt + 4800 - a
    omega
  have biasHi : year.toInt + 4800 = y + a := by change _ = (year.toInt + 4800 - a) + a; omega
  change _ ↔ (0 ≤ y ∧ y < 65536)
  unfold encodeWord1 inverseWord
  rw [aWord]
  by_cases safe : inverseSignedRange year.toInt a
  · rw [ite_eq_left safe]
    dsimp only
    change some (signed32 (u32 ((date.day : Int) + (153 * unsigned 16 (u32 m) + 2) / 5 +
      yearDays (unsigned 16 y) - 1) - 2472632)) = some epochDay ↔ _
    rw [mWord, inverseResidue, Option.some.injEq]
    let yy := unsigned 16 y
    have yyFit : 0 ≤ yy ∧ yy < 65536 := by change 0 ≤ y % 65536 ∧ y % 65536 < 65536; omega
    have shifted : (date.day : Int) + (153 * m + 2) / 5 + yearDays yy - (1 + 2472632) =
        yearDays yy + t - 2472632 := by dsimp only [t]; omega
    have fits : -2147483648 ≤ yearDays yy + t - 2472632 ∧
        yearDays yy + t - 2472632 < 2147483648 := by unfold yearDays; omega
    rw [shifted, signed32, Int.bmod_eq_of_le fits.1 fits.2, exactDay]
    constructor
    · intro equal
      have hy : yy = y := yearDays_strictMono.injective (by omega)
      omega
    · intro fits
      rw [show yy = y from Int.emod_eq_of_lt fits.1 fits.2]
  · rw [ite_eq_right safe]
    simp only [reduceCtorEq, false_iff]
    intro fits
    exact safe ⟨by omega, biasLo⟩

end Silmaril.Proofs.Numeric.Gregorian.BoostPadding
