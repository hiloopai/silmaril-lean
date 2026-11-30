module

public import Silmaril.Numeric.Gregorian.JoffeBuckets.Defs
import Silmaril.Proofs.Numeric.Gregorian.JoffeBuckets.Core

/-! Table certificate and Int32 refinement for the L1 header. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.JoffeBuckets

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.JoffeBuckets
open Silmaril.Numeric.Gregorian.JoffeBuckets.Internal
open Silmaril.Numeric.Gregorian.Joffe.Internal

theorem l1_offsets : ∀ bucket : Fin 8,
    let eras := l1EraShift (bucket.val : Int)
    (l1DayOffset bucket).toInt =
      719468 + 146097 * eras - (if bucket.val = 4 then 4294967296 else 0) ∧
    (l1YearOffset bucket).toInt = 400 * eras := by decide

theorem l1_bucket_word (day : Int32) :
    ((l1BucketWord day).val : Int) = l1Bucket day.toInt ∧
    (l1BucketWord day).val = (day.toUInt32 >>> 29).toNat := by
  have shift := shiftValue day.toInt (29 : Fin 32)
  rw [← signedToUnsigned] at shift
  change (((day.toUInt32 >>> 29).toNat) : Int) = l1Bucket day.toInt at shift
  unfold l1Bucket at shift
  have hlt : (day.toUInt32 >>> 29).toNat < 8 := by omega
  have idx : (l1BucketWord day).val = (day.toUInt32 >>> 29).toNat := Nat.mod_eq_of_lt hlt
  exact ⟨by rw [idx]; exact shift, idx⟩

theorem l1_reduced_bounds (day : Int) (lo : -2147483648 ≤ day) (hi : day ≤ 2147483647) :
    let bucket := l1Bucket day
    let j := (bucket + 4) % 8
    let r := day % 536870912
    let days := day + 719468 + 146097 * l1EraShift bucket
    0 ≤ bucket ∧ bucket < 8 ∧ day = (j - 4) * 536870912 + r ∧
      days = 719468 + (j - 4) * 110534 + r ∧ 277332 ≤ days ∧ days ≤ 537921981 := by
  have residue : day % 4294967296 = if day < 0 then day + 4294967296 else day := by
    split <;> omega
  have reorder : (l1Bucket day + 4) % 8 = day / 536870912 + 4 := by
    rw [l1Bucket, residue]
    split <;> omega
  simp only [reorder, l1EraShift]
  unfold l1Bucket
  omega

theorem l1_eq (day : Int) : l1 day = CivilDate.ofEpochDay day :=
  march_eq day (l1EraShift (l1Bucket day))

theorem l1Word_eq (day : Int32) : l1Word day = l1 day.toInt := by
  let bucket := l1BucketWord day
  let eras := l1EraShift (l1Bucket day.toInt)
  let days := day.toInt + 719468 + 146097 * eras
  have hi := day.toInt_le
  have lo := day.le_toInt
  obtain ⟨offset, year⟩ := l1_offsets bucket
  have hbucket : (bucket.val : Int) = l1Bucket day.toInt := (l1_bucket_word day).1
  rw [hbucket] at offset year
  have normDays : day.toUInt32 + (l1DayOffset bucket).toUInt32 = UInt32.ofInt days := by
    rw [signedToUnsigned day, signedToUnsigned (l1DayOffset bucket), ← UInt32.ofInt_add, offset]
    change UInt32.ofInt (day.toInt + (719468 + 146097 * eras -
      (if bucket.val = 4 then 4294967296 else 0))) = _
    apply UInt32.toNat_inj.mp
    rw [← Int.ofNat_inj, unsignedValue, unsignedValue]
    dsimp only [days]
    split <;> omega
  have normQuarter : UInt32.ofInt days * 4 + 3 = UInt32.ofInt (4 * days + 3) := by
    change UInt32.ofInt days * UInt32.ofInt 4 + UInt32.ofInt 3 = _
    rw [← UInt32.ofInt_mul, ← UInt32.ofInt_add, Int.mul_comm]
  obtain ⟨_, _, _, _, daysLo, daysHi⟩ := l1_reduced_bounds day.toInt lo hi
  change 277332 ≤ days at daysLo
  change days ≤ 537921981 at daysHi
  have erasBounds : -11022 ≤ eras ∧ eras ≤ 14696 := by dsimp [eras, l1EraShift]; omega
  unfold l1Word l1
  dsimp only
  rw [normDays, normQuarter, signedToUnsigned (l1YearOffset bucket), year]
  exact marchWord_refines days (400 * eras) (by omega) (by omega) (by omega) (by omega)

end Silmaril.Proofs.Numeric.Gregorian.JoffeBuckets
