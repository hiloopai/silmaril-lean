module

public import Silmaril.Numeric.Gregorian.NeriSchneiderEras.Defs
import Silmaril.Proofs.Numeric.Gregorian.NeriSchneiderEras.Decode
import Silmaril.Numeric.Gregorian.AlgorithmBridge.Thms
import Silmaril.Numeric.Gregorian.DateConversionComparison.Thms
import Init.Data.SInt.Lemmas

public section

namespace Silmaril.Proofs.Numeric.Gregorian.NeriSchneiderEras

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.NeriSchneiderEras
open DateConversionComparison (Int32DayRange)
open DateConversionReferences
open DateConversionReferences.Internal (marchYear unsigned)

theorem encode_exact {date : CivilDate} (valid : date.Valid) :
    date.toEpochDay? = some (encode date) := by
  rw [NeriSchneider.encode_exact valid]
  simp only [Option.some.injEq, NeriSchneider.encode, encode]
  let j : Int := if date.month ≤ 2 then 1 else 0
  let y := date.year + NeriSchneider.yearShift - j
  have bias : date.year + yearBias - j = y + 5844800 := by
    dsimp only [y, yearBias, eraBias, NeriSchneider.yearShift]
    omega
  rw [bias]
  change 1461 * y / 4 - y / 100 + y / 100 / 4 + _ + (date.day : Int) - 1 -
    NeriSchneider.dayShift = 365 * (y + 5844800) + (y + 5844800) / 4 -
      (y + 5844800) / 100 + (y + 5844800) / 100 / 4 + _ + ((date.day : Int) - 1) - dayBias
  have q₄ : (y + 5844800) / 4 = y / 4 + 1461200 := by omega
  have q₁₀₀ : (y + 5844800) / 100 = y / 100 + 58448 := by omega
  have q₄₀₀ : (y / 100 + 58448) / 4 = y / 100 / 4 + 14612 := by omega
  rw [q₄, q₁₀₀, q₄₀₀]
  unfold dayBias eraBias NeriSchneider.dayShift
  omega

private theorem day_le_31 {date : CivilDate} (valid : date.Valid) : date.day ≤ 31 := by
  have hi := valid.2.2.2
  rw [daysInMonth_eq, ite_eq_left ⟨valid.1, valid.2.1⟩] at hi
  split at hi <;> split at hi <;> omega

private theorem word_eq_iff (x y : Int) :
    Int32.ofInt x = Int32.ofInt y ↔ x % 4294967296 = y % 4294967296 := by
  rw [← Int32.toBitVec_inj, Int32.toBitVec_ofInt, Int32.toBitVec_ofInt, ← BitVec.toNat_inj,
    BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  change (x % 4294967296).toNat = (y % 4294967296).toNat ↔ _
  constructor
  · intro h
    have eq := congrArg (fun n : Nat => (n : Int)) h
    rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at eq
  · exact congrArg Int.toNat

private theorem word_formula (year : Int32) (month day : UInt32)
    (valid : (⟨year.toInt, month.toNat, day.toNat⟩ : CivilDate).Valid) :
    let date : CivilDate := ⟨year.toInt, month.toNat, day.toNat⟩
    let y := marchYear date + yearBias
    let u := unsigned 32 y
    let m := (date.month : Int) + 12 * (if date.month ≤ 2 then 1 else 0)
    encodeWord year month day =
      Int32.ofInt (365 * u + u / 4 - u / 100 + u / 100 / 4 +
        (979 * m - 2919) / 32 + ((date.day : Int) - 1) - dayBias) := by
  let date : CivilDate := ⟨year.toInt, month.toNat, day.toNat⟩
  let j : Int := if date.month ≤ 2 then 1 else 0
  let y := marchYear date + yearBias
  let u := unsigned 32 y
  let m := (date.month : Int) + 12 * j
  let d := (date.day : Int) - 1
  have yearCast : unsigned 32 (unsigned 32 year.toInt + yearBias - j) = u := by
    unfold u unsigned
    rw [Int.sub_eq_add_neg, Int.add_assoc, Int.emod_add_emod]
    congr 1
    change year.toInt + (yearBias + -j) = year.toInt - j + yearBias
    omega
  have mLo := valid.1
  have mHi := valid.2.1
  have dLo : 1 ≤ day.toNat := valid.2.2.1
  have dHi : day.toNat ≤ 31 := day_le_31 valid
  have monthFit : 3 ≤ m ∧ m ≤ 14 := by
    change 1 ≤ date.month at mLo
    change date.month ≤ 12 at mHi
    dsimp only [m, j]
    split <;> omega
  have mCast : unsigned 32 m = m := Int.emod_eq_of_lt (by omega) (by omega)
  have dCast : unsigned 32 d = d := Int.emod_eq_of_lt (by dsimp [d, date]; omega)
    (by dsimp [d, date]; omega)
  have product : unsigned 32 (979 * m - 2919) = 979 * m - 2919 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  let yearDays := 365 * u + u / 4 - u / 100 + u / 100 / 4
  let monthDays := (979 * m - 2919) / 32
  change encodeWord year month day = Int32.ofInt (yearDays + monthDays + d - dayBias)
  unfold encodeWord
  dsimp only
  rw [yearCast, show unsigned 32 ((month.toNat : Int) + 12 * j) = m from mCast,
    show unsigned 32 ((day.toNat : Int) - 1) = d from dCast, product]
  apply (word_eq_iff _ _).2
  change (((yearDays % 4294967296 + monthDays + d) % 4294967296) - dayBias) % 4294967296 = _
  rw [Int.emod_sub_emod, show yearDays % 4294967296 + monthDays + d - dayBias =
    yearDays % 4294967296 + (monthDays + d - dayBias) by omega, Int.emod_add_emod]
  congr 1
  omega

theorem encodeWord_eq (year : Int32) (month day : UInt32)
    (valid : (⟨year.toInt, month.toNat, day.toNat⟩ : CivilDate).Valid)
    (aligned : AlignedYear ⟨year.toInt, month.toNat, day.toNat⟩) :
    encodeWord year month day = Int32.ofInt (encode ⟨year.toInt, month.toNat, day.toNat⟩) := by
  rw [word_formula year month day valid]
  dsimp only
  rw [show unsigned 32 (marchYear ⟨year.toInt, month.toNat, day.toNat⟩ + yearBias) =
    marchYear ⟨year.toInt, month.toNat, day.toNat⟩ + yearBias from
      Int.emod_eq_of_lt aligned.1 aligned.2]
  congr 1
  unfold encode marchYear
  dsimp only
  have eq : ∀ j : Int, year.toInt - j + yearBias = year.toInt + yearBias - j := by
    intro j
    omega
  rw [eq]

theorem encodeWord_exact_iff (year : Int32) (month day : UInt32)
    (valid : (⟨year.toInt, month.toNat, day.toNat⟩ : CivilDate).Valid) :
    let date : CivilDate := ⟨year.toInt, month.toNat, day.toNat⟩
    (encodeWord year month day).toInt = encode date ↔ EncodeRange date := by
  let date : CivilDate := ⟨year.toInt, month.toNat, day.toNat⟩
  let y := marchYear date + yearBias
  change (encodeWord year month day).toInt = encode date ↔ EncodeRange date
  constructor
  · intro h
    have signed := DateConversionComparison.int32_dayRange_toInt (encodeWord year month day)
    rw [h] at signed
    refine ⟨valid, ?_, signed⟩
    have yearLo : -2147483648 ≤ year.toInt := year.le_toInt
    have yearHi : year.toInt ≤ 2147483647 := year.toInt_le
    have fit : -4294967296 ≤ y ∧ y < 4294967296 := by
      dsimp [y, date, marchYear, yearBias, eraBias]
      split <;> omega
    refine ⟨?_, fit.2⟩
    by_contra lower
    have residue : unsigned 32 y = y + 4294967296 := by
      change y % 4294967296 = _
      rw [← Int.add_emod_right y 4294967296, Int.emod_eq_of_lt (by omega) (by omega)]
    let u := y + 4294967296
    -- The 365 * y term keeps its residue. The divided terms change by a nonzero residue.
    let adjustment := u / 4 - y / 4 - (u / 100 - y / 100) + (u / 100 / 4 - y / 100 / 4)
    have positive : 0 < adjustment ∧ adjustment < 4294967296 := by
      dsimp [adjustment, u]
      omega
    have words := congrArg Int32.ofInt h
    rw [Int32.ofInt_toInt, word_formula year month day valid] at words
    dsimp only at words
    rw [show unsigned 32 (marchYear date + yearBias) = u from residue] at words
    let m := (date.month : Int) + 12 * (if date.month ≤ 2 then 1 else 0)
    have eq : 365 * u + u / 4 - u / 100 + u / 100 / 4 + (979 * m - 2919) / 32 +
        ((date.day : Int) - 1) - dayBias = encode date + adjustment + 365 * 4294967296 := by
      unfold encode
      dsimp only
      have bias : date.year + yearBias - (if date.month ≤ 2 then 1 else 0) = y := by
        dsimp [y, marchYear]
        omega
      rw [bias]
      change 365 * u + u / 4 - u / 100 + u / 100 / 4 + (979 * m - 2919) / 32 +
        ((date.day : Int) - 1) - dayBias =
        365 * y + y / 4 - y / 100 + y / 100 / 4 + (979 * m - 2919) / 32 +
          ((date.day : Int) - 1) - dayBias + adjustment + 365 * 4294967296
      dsimp only [adjustment]
      have shift : u = y + 4294967296 := rfl
      omega
    change Int32.ofInt (365 * u + u / 4 - u / 100 + u / 100 / 4 + (979 * m - 2919) / 32 +
      ((date.day : Int) - 1) - dayBias) = Int32.ofInt (encode date) at words
    rw [eq] at words
    have bits := (word_eq_iff _ _).1 words
    rw [Int.add_mul_emod_self_right] at bits
    have cancel := Int.emod_add_cancel_left (m := adjustment) (k := 0)
      (n := 4294967296) (i := encode date)
    have zero := cancel.1 (by simpa only [Int.add_zero] using bits)
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ adjustment) positive.2] at zero
    change adjustment = 0 at zero
    omega
  · intro range
    rw [encodeWord_eq year month day range.1 range.2.1,
      DateConversionComparison.int32_toInt_ofInt range.2.2]

private theorem biasedEra (day : Int) :
    (marchYear (CivilDate.ofEpochDay day) + yearBias) / 400 = (day + dayBias) / 146097 := by
  have h := CivilDate.ofEpochDay_march_era day
  change marchYear (CivilDate.ofEpochDay day) / 400 = (day + 719468) / 146097 at h
  have y : (marchYear (CivilDate.ofEpochDay day) + yearBias) / 400 =
      marchYear (CivilDate.ofEpochDay day) / 400 + 14694 := by
    have shift : yearBias = 400 * 14694 := rfl
    rw [shift, Int.add_mul_ediv_left _ _ (by decide : (400 : Int) ≠ 0)]
  have d : (day + dayBias) / 146097 = (day + 719468) / 146097 + 14694 := by
    have shift : day + dayBias = (day + 719468) + 146097 * 14694 := by
      unfold dayBias eraBias
      omega
    rw [shift, Int.add_mul_ediv_left _ _ (by decide : (146097 : Int) ≠ 0)]
  rw [y, d, h]

private theorem aligned_of_day {day : Int} (lo : 0 ≤ day + dayBias)
    (hi : day + dayBias < 4294967296) :
    AlignedYear (CivilDate.ofEpochDay day) ∧ Int32DayRange (CivilDate.ofEpochDay day).year := by
  have era := biasedEra day
  have lower : 0 ≤ (day + dayBias) / 146097 := by omega
  have upper : (day + dayBias) / 146097 ≤ 29398 := by omega
  have fit : 0 ≤ marchYear (CivilDate.ofEpochDay day) + yearBias ∧
      marchYear (CivilDate.ofEpochDay day) + yearBias < 11759600 := by omega
  refine ⟨⟨fit.1, by omega⟩, ?_⟩
  unfold marchYear yearBias eraBias at fit
  unfold Int32DayRange
  split at fit <;> omega

theorem encodeRange_iff {date : CivilDate} {day : Int} (h : date.toEpochDay? = some day) :
    EncodeRange date ↔ -2147468786 ≤ day ∧ day ≤ 2147483647 := by
  have valid : date.Valid := by
    by_contra bad
    rw [(CivilDate.toEpochDay?_eq_none_iff date).2 bad] at h
    contradiction
  have eq := Option.some.inj ((encode_exact valid).symm.trans h)
  have dateEq := CivilDate.ofEpochDay_toEpochDay? h
  unfold EncodeRange
  rw [eq]
  constructor
  · rintro ⟨_, aligned, range⟩
    have fit := aligned.1
    rw [← dateEq] at fit
    have era := biasedEra day
    have lo : 0 ≤ day + dayBias := by omega
    change 0 ≤ day + 2147468786 at lo
    exact ⟨by omega, range.2⟩
  · rintro ⟨lo, hi⟩
    have fit := aligned_of_day (day := day) (by change 0 ≤ day + 2147468786; omega)
      (by change day + 2147468786 < 4294967296; omega)
    exact ⟨valid, dateEq ▸ fit.1, ⟨by omega, hi⟩⟩

theorem encodeWord_decodeWord (day : Int32) :
    let date := decodeWord day
    encodeWord (Int32.ofInt date.year) (UInt32.ofNat date.month) (UInt32.ofNat date.day) = day := by
  let d := effectiveDay day
  have lo : -2147483648 ≤ day.toInt := day.le_toInt
  have hi : day.toInt ≤ 2147483647 := day.toInt_le
  have fit : 0 ≤ d + dayBias ∧ d + dayBias < 4294967296 := by
    dsimp only [d]
    unfold effectiveDay
    split <;> unfold dayBias eraBias at * <;> omega
  obtain ⟨aligned, yearFit⟩ := aligned_of_day fit.1 fit.2
  have valid := CivilDate.ofEpochDay_valid d
  let date := CivilDate.ofEpochDay d
  have castYear : (Int32.ofInt date.year).toInt = date.year :=
    DateConversionComparison.int32_toInt_ofInt yearFit
  have castMonth : (UInt32.ofNat date.month).toNat = date.month := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]
    have := valid.2.1
    change date.month ≤ 12 at this
    change date.month < 4294967296
    omega
  have castDay : (UInt32.ofNat date.day).toNat = date.day := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]
    have := day_le_31 valid
    change date.day ≤ 31 at this
    change date.day < 4294967296
    omega
  have castDate : (⟨(Int32.ofInt date.year).toInt, (UInt32.ofNat date.month).toNat,
      (UInt32.ofNat date.day).toNat⟩ : CivilDate) = date := by
    rw [castYear, castMonth, castDay]
  have exactDay := Option.some.inj ((encode_exact valid).symm.trans (CivilDate.toEpochDay?_ofEpochDay d))
  dsimp only
  rw [decodeWord_eq, encodeWord_eq _ _ _ (castDate.symm ▸ valid) (castDate.symm ▸ aligned),
    castDate, exactDay]
  rw [← Int32.ofInt_toInt day]
  apply (word_eq_iff _ _).2
  change effectiveDay day % 4294967296 = _
  unfold effectiveDay
  split
  · rfl
  · exact (Int.add_emod_right day.toInt 4294967296)

end Silmaril.Proofs.Numeric.Gregorian.NeriSchneiderEras
