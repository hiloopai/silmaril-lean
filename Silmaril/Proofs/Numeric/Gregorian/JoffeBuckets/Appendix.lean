module

public import Silmaril.Numeric.Gregorian.JoffeBuckets.Defs
import Silmaril.Proofs.Numeric.Gregorian.JoffeBuckets.Core
import Silmaril.Numeric.Gregorian.Joffe.Thms

/-! Bounds and word refinement for the Appendix A bucket family. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.JoffeBuckets

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.JoffeBuckets
open Silmaril.Numeric.Gregorian.JoffeBuckets.Internal
open Silmaril.Numeric.Gregorian.Joffe.Internal

private theorem count_times_size : ∀ bits : Fin 32,
    bucketCount bits * bucketSize bits = 4294967296 := by decide

theorem appendix_limits : ∀ bits : Fin 32,
    (erasPerBucket bits = 0 ↔ bits.val ≤ 17) ∧
    (maxMarchDay bits ≤ 1073719775 ↔ 19 ≤ bits.val ∧ bits.val ≤ 29) ∧
    (4 * maxMarchDay bits + 3 < 4294967296 ↔ 19 ≤ bits.val ∧ bits.val ≤ 29) ∧
    (4 * appendixTableMax bits + 3 < 4294967296 ↔ 19 ≤ bits.val ∧ bits.val ≤ 29) := by
  decide

theorem appendix_table_bound (bits : Fin 32) :
    appendixTableMax bits = maxMarchDay bits + 588233 - bucketRemainder bits ∧
      maxMarchDay bits ≤ appendixTableMax bits := by
  have split := Int.mul_ediv_add_emod (bucketSize bits) 146097
  change 146097 * erasPerBucket bits + bucketRemainder bits = bucketSize bits at split
  have rem := Int.emod_lt_of_pos (bucketSize bits) (by decide : (0 : Int) < 146097)
  change bucketRemainder bits < 146097 at rem
  unfold appendixTableMax maxMarchDay
  omega

theorem appendix_reduced_bounds (bits : Fin 32) (day : Int)
    (lo : -2147483648 ≤ day) (hi : day ≤ 2147483647) :
    let u := day + 2147483648
    let b := u / bucketSize bits
    let t := u % bucketSize bits
    let eras := b * erasPerBucket bits
    let days := u - 146097 * eras + 131235
    u = b * bucketSize bits + t ∧ 0 ≤ b ∧ b < bucketCount bits ∧
      0 ≤ t ∧ t < bucketSize bits ∧ days = b * bucketRemainder bits + t + 131235 ∧
      131235 ≤ days ∧ days ≤ maxMarchDay bits ∧ 0 ≤ eras ∧ eras ≤ 29398 := by
  let u := day + 2147483648
  let b := u / bucketSize bits
  let t := u % bucketSize bits
  let eras := b * erasPerBucket bits
  let days := u - 146097 * eras + 131235
  have sizePos : 0 < bucketSize bits := Int.pow_pos (by decide)
  have ulo : 0 ≤ u := by dsimp [u]; omega
  have uhi : u < 4294967296 := by dsimp [u]; omega
  have bLo : 0 ≤ b := Int.ediv_nonneg ulo (Int.le_of_lt sizePos)
  have bHi : b < bucketCount bits :=
    (Int.ediv_lt_iff_lt_mul sizePos).2 (by rw [count_times_size]; exact uhi)
  have tLo : 0 ≤ t := Int.emod_nonneg _ (Int.ne_of_gt sizePos)
  have tHi : t < bucketSize bits := Int.emod_lt_of_pos _ sizePos
  have decomp : u = b * bucketSize bits + t := by
    rw [Int.add_comm]
    exact (Int.emod_add_ediv_mul u (bucketSize bits)).symm
  have rest : bucketSize bits - 146097 * erasPerBucket bits = bucketRemainder bits := by
    have h := Int.mul_ediv_add_emod (bucketSize bits) 146097
    change 146097 * erasPerBucket bits + bucketRemainder bits = bucketSize bits at h
    omega
  have stride : 146097 * eras = b * (146097 * erasPerBucket bits) := by
    dsimp only [eras]
    rw [← Int.mul_assoc, Int.mul_comm 146097 b, Int.mul_assoc]
  have daysEq : days = b * bucketRemainder bits + t + 131235 := by
    dsimp only [days]
    rw [stride, ← rest, Int.mul_sub]
    omega
  have remainderLo : 0 ≤ bucketRemainder bits := Int.emod_nonneg _ (by decide)
  have productLo := Int.mul_nonneg bLo remainderLo
  have productHi := Int.mul_le_mul_of_nonneg_right (by omega : b ≤ bucketCount bits - 1) remainderLo
  have daysLo : 131235 ≤ days := by omega
  have daysHi : days ≤ maxMarchDay bits := by unfold maxMarchDay; omega
  have erasLo : 0 ≤ eras := Int.mul_nonneg bLo (Int.ediv_nonneg (Int.le_of_lt sizePos) (by decide))
  have erasHi : eras ≤ 29398 := by dsimp only [days] at daysLo; omega
  exact ⟨decomp, bLo, bHi, tLo, tHi, daysEq, daysLo, daysHi, erasLo, erasHi⟩

theorem appendix_max_attained : ∀ bits : Fin 32,
    4294967295 - 146097 * (4294967295 / bucketSize bits * erasPerBucket bits) + 131235 =
      maxMarchDay bits := by decide

theorem appendix_eq (bits : Fin 32) (day : Int) : appendix bits day = CivilDate.ofEpochDay day := by
  let eras := (day + 2147483648) / bucketSize bits * erasPerBucket bits
  change march (day + 2147483648 - 146097 * eras + 131235) (5878000 - 400 * eras) = _
  have coord : day + 2147483648 - 146097 * eras + 131235 =
      day + 719468 + 146097 * (14695 - eras) := by rw [Int.mul_sub]; omega
  rw [coord, show 5878000 - 400 * eras = 400 * (14695 - eras) by rw [Int.mul_sub]; rfl]
  exact march_eq day (14695 - eras)

theorem appendixWord_eq (bits : Fin 32) (lower : 19 ≤ bits.val) (upper : bits.val ≤ 29) (day : Int32) :
    appendixWord bits day = appendix bits day.toInt := by
  let u := day.toInt + 2147483648
  let b := u / bucketSize bits
  let eras := b * erasPerBucket bits
  let days := u - 146097 * eras + 131235
  let shift := 5878000 - 400 * eras
  let f := julianMapWord (UInt32.ofInt (4 * days + 3))
  have lo : -2147483648 ≤ day.toInt := day.le_toInt
  have hi : day.toInt ≤ 2147483647 := day.toInt_le
  have uLo : 0 ≤ u := by dsimp [u]; omega
  have uHi : u < 4294967296 := by dsimp [u]; omega
  have sum : (day.toInt64 + 2147483648).toInt = u := by
    rw [Int64.toInt_add, Int32.toInt_toInt64]
    change u.bmod 18446744073709551616 = u
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have bias : (day.toInt64 + 2147483648).toUInt64.toUInt32 = UInt32.ofInt u := by
    rw [← wideToUnsigned, ← sum, Int64.ofInt_toInt]
  have bucket : UInt32.ofInt u >>> UInt32.ofNat bits.val = UInt32.ofInt b := by
    rw [← wordOfValue (UInt32.ofInt u >>> UInt32.ofNat bits.val), shiftValue,
      Int.emod_eq_of_lt uLo uHi]
    rfl
  have quarter : (UInt32.ofInt u - UInt32.ofInt (146097 * erasPerBucket bits) * UInt32.ofInt b) * 4 +
      524943 = UInt32.ofInt (4 * days + 3) := by
    change (_ - _ * _) * UInt32.ofInt 4 + UInt32.ofInt 524943 = _
    rw [← UInt32.ofInt_mul, wordSub, ← UInt32.ofInt_mul, ← UInt32.ofInt_add]
    have stride : 146097 * erasPerBucket bits * b = 146097 * eras := by
      dsimp only [eras]
      ac_rfl
    rw [stride]
    have normalized : (u - 146097 * eras) * 4 + 524943 = 4 * days + 3 := by
      dsimp only [days]
      omega
    rw [normalized]
  have year : f.years + UInt32.ofInt b * UInt32.ofInt (400 * erasPerBucket bits) + f.bump - 5878000 =
      f.years - UInt32.ofInt shift + f.bump := by
    have product : UInt32.ofInt b * UInt32.ofInt (400 * erasPerBucket bits) =
        UInt32.ofInt (400 * eras) := by
      rw [← UInt32.ofInt_mul]
      have commute : b * (400 * erasPerBucket bits) = 400 * eras := by
        dsimp only [eras]
        ac_rfl
      rw [commute]
    rw [product]
    change _ - UInt32.ofInt 5878000 = f.years - UInt32.ofInt (5878000 - 400 * eras) + f.bump
    rw [← wordSub]
    simp only [UInt32.sub_eq_add_neg, UInt32.neg_add, UInt32.neg_neg]
    ac_rfl
  obtain ⟨_, _, _, _, _, _, daysLo, daysHi, erasLo, erasHi⟩ :=
    appendix_reduced_bounds bits day.toInt lo hi
  change 131235 ≤ days at daysLo
  change days ≤ maxMarchDay bits at daysHi
  change 0 ≤ eras at erasLo
  change eras ≤ 29398 at erasHi
  have safe := (appendix_limits bits).2.1.mpr ⟨lower, upper⟩
  unfold appendixWord appendix
  dsimp only
  rw [bias, bucket, quarter, year]
  exact marchWord_refines days shift (by omega) (by omega) (by dsimp [shift]; omega)
    (by dsimp [shift]; omega)

private theorem upperDate :
    CivilDate.ofEpochDay 2147483647 = ⟨5881580, 7, 11⟩ := by
  change CivilDate.ofEpochDay (2147483647 : Int32).toInt = _
  rw [← Joffe.article2Word_eq_ofEpochDay (2147483647 : Int32)]
  decide

theorem appendix_outside_fails : ∀ bits : Fin 32,
    (bits.val < 19 ∨ 29 < bits.val) →
    appendixWord bits 2147483647 ≠ CivilDate.ofEpochDay 2147483647 := by
  simp only [upperDate]
  decide

end Silmaril.Proofs.Numeric.Gregorian.JoffeBuckets
