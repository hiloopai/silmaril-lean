module

public import Silmaril.Numeric.Gregorian.NeriSchneiderEras.Defs
import Silmaril.Numeric.Gregorian.AlgorithmBridge.Thms
import Silmaril.Numeric.Gregorian.DateConversionReferences.Thms
import Init.Data.SInt.Lemmas

public section

namespace Silmaril.Proofs.Numeric.Gregorian.NeriSchneiderEras

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.NeriSchneiderEras
open DateConversionReferences
open DateConversionReferences.Internal (signed32 unsigned)

theorem decode_exact (day : Int) : decode day = CivilDate.ofEpochDay day := by
  let n := day + dayBias
  let d := n % 146097 - NeriSchneider.dayShift
  let k := n / 146097 - eraBias + 82
  have hDay : day = d + 146097 * k := by
    dsimp [d, k, n, dayBias, NeriSchneider.dayShift]
    omega
  change { NeriSchneider.decode d with year := (NeriSchneider.decode d).year +
    NeriSchneider.yearShift + 400 * (n / 146097 - eraBias) } = CivilDate.ofEpochDay day
  rw [NeriSchneider.decode_exact, congrArg CivilDate.ofEpochDay hDay, CivilDate.ofEpochDay_shift400]
  apply CivilDate.ext
  · dsimp [k, NeriSchneider.yearShift]
    omega
  · rfl
  · rfl

private theorem signed32_eq {x : Int} (lo : -2147483648 ≤ x) (hi : x < 2147483648) :
    signed32 x = x := by
  change (if x % 4294967296 < 2147483648 then x % 4294967296
    else x % 4294967296 - 4294967296) = x
  by_cases h : 0 ≤ x
  · rw [Int.emod_eq_of_lt h (by omega), ite_eq_left hi]
  · have low : x % 4294967296 = x + 4294967296 := by
      rw [← Int.add_emod_right x 4294967296, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [low, ite_eq_right (by omega)]
    omega

private theorem eraWord (r : Int) (lo : 0 ≤ r) (hi : r < 146097) :
    (decodeEraWord r).year ≤ 400 ∧ 0 ≤ (decodeEraWord r).year ∧
    decodeEraWord r =
      let date := NeriSchneider.decode (r - NeriSchneider.dayShift)
      { date with year := date.year + NeriSchneider.yearShift } := by
  let n₁ := unsigned 32 (4 * r + 3)
  let c := n₁ / 146097
  let n₂ := unsigned 32 (4 * (n₁ % 146097 / 4) + 3)
  let p₂ := unsigned 64 (2939745 * n₂)
  let z := p₂ / 4294967296
  let y := 100 * c + z + (if unsigned 32 p₂ / 2939745 / 4 ≥ 306 then 1 else 0)
  have cBounds : 0 ≤ c ∧ c ≤ 3 := by
    dsimp [c, n₁, unsigned]
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ 4 * r + 3) (by omega)]
    omega
  have n₂Bounds : 0 ≤ n₂ ∧ n₂ ≤ 146099 := by
    unfold n₂
    change 0 ≤ (4 * (n₁ % 146097 / 4) + 3) % 4294967296 ∧
      (4 * (n₁ % 146097 / 4) + 3) % 4294967296 ≤ 146099
    have fit : 0 ≤ 4 * (n₁ % 146097 / 4) + 3 ∧ 4 * (n₁ % 146097 / 4) + 3 ≤ 146099 := by
      omega
    rw [Int.emod_eq_of_lt fit.1 (by omega)]
    exact fit
  have zBounds : 0 ≤ z ∧ z ≤ 99 := by
    dsimp only [z, p₂]
    change 0 ≤ ((2939745 * n₂) % 18446744073709551616) / 4294967296 ∧
      ((2939745 * n₂) % 18446744073709551616) / 4294967296 ≤ 99
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ 2939745 * n₂) (by omega)]
    omega
  have zCast : unsigned 32 z = z := Int.emod_eq_of_lt zBounds.1 (by omega)
  have yBounds : 0 ≤ y ∧ y ≤ 400 := by
    dsimp only [y]
    split <;> omega
  have base : (decodeEraWord r).year = y := by
    unfold decodeEraWord
    change 100 * c + unsigned 32 z + _ = _
    rw [zCast]
  refine ⟨base ▸ yBounds.2, base ▸ yBounds.1, ?_⟩
  -- Rebasing by the ordinary decoder bias gives precisely the same EAF operands.
  have narrowRange : NeriSchneider.DayRange (r - NeriSchneider.dayShift) := by
    unfold NeriSchneider.DayRange NeriSchneider.dayShift
    omega
  have h := NeriSchneider.decodeCpp?_refines narrowRange
  unfold NeriSchneider.decodeCpp? at h
  rw [ite_eq_left narrowRange] at h
  dsimp only at h
  rw [Int.sub_add_cancel,
    show unsigned 32 r = r from Int.emod_eq_of_lt lo (by omega)] at h
  have sameFields : ({ decodeEraWord r with year := signed32 (y - NeriSchneider.yearShift) } :
      CivilDate) = NeriSchneider.decode (r - NeriSchneider.dayShift) := by
    apply Option.some.inj
    rw [← h]
    apply congrArg some
    apply CivilDate.ext
    · change signed32 (y - NeriSchneider.yearShift) =
        signed32 (100 * c + z - NeriSchneider.yearShift +
          (if unsigned 32 p₂ / 2939745 / 4 ≥ 306 then 1 else 0))
      congr 1
      dsimp only [y]
      omega
    · rfl
    · rfl
  have signedYear : signed32 (y - NeriSchneider.yearShift) = y - NeriSchneider.yearShift := by
    apply signed32_eq <;> unfold NeriSchneider.yearShift <;> omega
  rw [← sameFields, signedYear]
  apply CivilDate.ext
  · change (decodeEraWord r).year = y - NeriSchneider.yearShift + NeriSchneider.yearShift
    rw [base, Int.sub_add_cancel]
  · rfl
  · rfl

theorem decodeWord_eq (day : Int32) : decodeWord day = CivilDate.ofEpochDay (effectiveDay day) := by
  let n := unsigned 32 (day.toInt + dayBias)
  let r := n % 146097
  let e := n / 146097
  have shift : n = effectiveDay day + dayBias := by
    have lo : -2147483648 ≤ day.toInt := day.le_toInt
    have hi : day.toInt ≤ 2147483647 := day.toInt_le
    unfold effectiveDay
    dsimp only [n]
    change (day.toInt + dayBias) % 4294967296 = _
    split
    · apply Int.emod_eq_of_lt <;> unfold dayBias eraBias at * <;> omega
    · rw [← Int.add_emod_right (day.toInt + dayBias) 4294967296]
      rw [Int.emod_eq_of_lt] <;> unfold dayBias eraBias at * <;> omega
  have rLo : 0 ≤ r := by dsimp [r]; omega
  have rHi : r < 146097 := by dsimp [r]; omega
  obtain ⟨yHi, yLo, hEra⟩ := eraWord r rLo rHi
  have eBounds : 0 ≤ e ∧ e ≤ 29398 := by
    have nBounds : 0 ≤ n ∧ n < 4294967296 := by
      change 0 ≤ (day.toInt + dayBias) % 4294967296 ∧
        (day.toInt + dayBias) % 4294967296 < 4294967296
      omega
    dsimp only [e]
    omega
  have yExact : signed32 ((decodeEraWord r).year + 400 * e - yearBias) =
      (decodeEraWord r).year + 400 * e - yearBias := by
    apply signed32_eq <;> unfold yearBias eraBias <;> omega
  rw [← decode_exact]
  unfold decodeWord decode
  change { decodeEraWord r with year := signed32 ((decodeEraWord r).year + 400 * e - yearBias) } = _
  rw [yExact, ← shift]
  change { decodeEraWord r with year := (decodeEraWord r).year + 400 * e - yearBias } =
    { NeriSchneider.decode (r - NeriSchneider.dayShift) with
      year := (NeriSchneider.decode (r - NeriSchneider.dayShift)).year +
        NeriSchneider.yearShift + 400 * (e - eraBias) }
  rw [hEra]
  apply CivilDate.ext
  · change (NeriSchneider.decode (r - NeriSchneider.dayShift)).year + NeriSchneider.yearShift +
      400 * e - yearBias = (NeriSchneider.decode (r - NeriSchneider.dayShift)).year +
        NeriSchneider.yearShift + 400 * (e - eraBias)
    unfold yearBias
    omega
  · rfl
  · rfl

end Silmaril.Proofs.Numeric.Gregorian.NeriSchneiderEras
