module

public import Silmaril.Numeric.BenJoffeFast64Int32.Defs
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Numeric.BenJoffeFast64Int32.Decode
import Silmaril.Proofs.Numeric.BenJoffeFast64Int32.Words

public section

namespace Silmaril.Proofs.Numeric.BenJoffeFast64Int32

open Silmaril.Numeric
open Gregorian (CivilDate)
open BenJoffeFast64Int32

private theorem udiv_ofInt (a : Int) (d : Nat) (lo : 0 ≤ a) (hi : a < 2 ^ 32)
    (hd : d < 2 ^ 32) :
    BitVec.ofInt 32 a / BitVec.ofNat 32 d = BitVec.ofInt 32 (a / d) := by
  have quotientNonneg : 0 ≤ a / (d : Int) := Int.ediv_nonneg lo (Int.natCast_nonneg d)
  have quotientSmall : a / (d : Int) < 2 ^ 32 := (Int.ediv_le_self _ lo).trans_lt hi
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, toNat_ofInt_eq lo hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd,
    toNat_ofInt_eq quotientNonneg quotientSmall]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_ediv, Int.toNat_of_nonneg lo, Int.toNat_of_nonneg quotientNonneg]

private theorem encode_guard {date : CivilDate}
    (bounds : -5880000 < date.year ∧ date.year ≤ 5881600) : EncodeYearInRange date := by
  unfold EncodeYearInRange
  split <;> omega

theorem encode_guard_of_signedDay {date : CivilDate} {day : Int}
    (epoch : date.toEpochDay? = some day) (lo : -2147483648 ≤ day) (hi : day ≤ 2147483647) :
    EncodeYearInRange date := by
  have bounds := civil_year_bounds lo (show day ≤ dayShift from Int.le_trans hi (by decide))
  rw [CivilDate.ofEpochDay_toEpochDay? epoch] at bounds
  exact encode_guard bounds

theorem encodeWord_mod {date : CivilDate} {day : Int}
    (epoch : date.toEpochDay? = some day) (guard : EncodeYearInRange date) :
    encodeWord date = BitVec.ofInt 32 day := by
  have valid : date.Valid := by
    by_contra invalid
    rw [(CivilDate.toEpochDay?_eq_none_iff date).mpr invalid] at epoch
    contradiction
  have hm := valid.1
  have hm' := valid.2.1
  let bump := date.month ≤ 2
  let marchYear := date.year - (if bump then 1 else 0)
  let yrs := marchYear + 5880000
  let marchMonth := (date.month : Int) + (if bump then 12 else 0)
  let num := 979 * marchMonth - 2919
  have signedYear : (BitVec.ofInt 32 date.year).toInt = date.year := by
    have ⟨lo, hi⟩ := guard
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> split at lo <;> omega
  have signedMonth : (BitVec.ofNat 32 date.month).toInt = (date.month : Int) := by
    change (BitVec.ofInt 32 (date.month : Int)).toInt = (date.month : Int)
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  have bumpWord : (BitVec.ofNat 32 date.month ≤ (2 : BitVec 32)) ↔ bump := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have yrsWord : BitVec.ofInt 32 (date.year + 5880000) - (if bump then 1 else 0) =
      BitVec.ofInt 32 yrs := by
    have b : (if bump then (1 : BitVec 32) else 0) =
        BitVec.ofInt 32 (if bump then 1 else 0) := by split <;> rfl
    rw [b, ← ofInt_sub]
    congr 1
    dsimp only [yrs, marchYear]
    omega
  have numWord : 979 * (date.month : Int) + (if bump then 8829 else -2919) = num := by
    dsimp only [num, marchMonth]
    split <;> omega
  have yrsRange : 0 ≤ yrs ∧ yrs < 2 ^ 32 := by
    have ⟨lo, hi⟩ := guard
    change 0 ≤ marchYear + 5880000 ∧ marchYear + 5880000 < 2 ^ 32
    dsimp only [marchYear]
    split <;> simp_all only [bump, ite_true, ite_false] <;> omega
  have numRange : 0 ≤ num ∧ num < 2 ^ 31 := by
    dsimp only [num, marchMonth]
    unfold bump
    split <;> omega
  have div4 : BitVec.ofInt 32 yrs / 4 = BitVec.ofInt 32 (yrs / 4) :=
    udiv_ofInt yrs 4 yrsRange.1 yrsRange.2 (by decide)
  have div100 : BitVec.ofInt 32 yrs / 100 = BitVec.ofInt 32 (yrs / 100) :=
    udiv_ofInt yrs 100 yrsRange.1 yrsRange.2 (by decide)
  have cenRange : 0 ≤ yrs / 100 ∧ yrs / 100 < 2 ^ 32 := by omega
  have cenDiv4 : BitVec.ofInt 32 (yrs / 100) / 4 = BitVec.ofInt 32 (yrs / 100 / 4) :=
    udiv_ofInt (yrs / 100) 4 cenRange.1 cenRange.2 (by decide)
  have monthDiv : BitVec.ofInt 32 num / 32 = BitVec.ofInt 32 (num / 32) :=
    udiv_ofInt num 32 numRange.1 (by omega) (by decide)
  unfold encodeWord
  simp only [bumpWord, signedYear, yrsWord, signedMonth, numWord]
  rw [div4, div100, cenDiv4, monthDiv]
  change BitVec.ofInt 32 yrs * BitVec.ofInt 32 365 + BitVec.ofInt 32 (yrs / 4) -
      BitVec.ofInt 32 (yrs / 100) + BitVec.ofInt 32 (yrs / 100 / 4) +
      BitVec.ofInt 32 (num / 32) + BitVec.ofInt 32 (date.day : Int) -
      BitVec.ofInt 32 2148345369 = _
  simp only [← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← ofInt_sub]
  congr 1
  have abstractEpoch := Option.some.inj ((BenJoffeFastDate64.encode_eq valid).symm.trans epoch)
  change 365 * marchYear + marchYear / 4 - marchYear / 100 + marchYear / 400 - 719468 +
    num / 32 + (date.day : Int) - 1 = day at abstractEpoch
  rw [Int.ediv_ediv_of_nonneg (by decide : 0 ≤ (100 : Int))]
  change yrs * 365 + yrs / 4 - yrs / 100 + yrs / 400 + num / 32 + (date.day : Int) -
    2148345369 = day
  dsimp only [yrs]
  rw [Int.add_ediv_of_dvd_right (by decide : (4 : Int) ∣ 5880000),
    Int.add_ediv_of_dvd_right (by decide : (100 : Int) ∣ 5880000),
    Int.add_ediv_of_dvd_right (by decide : (400 : Int) ∣ 5880000)]
  omega

theorem encodeWord_decodeWord (profile : BenJoffeFastDate64.Profile) (day : BitVec 32) :
    encodeWord (decodeWord profile day) = day := by
  have bounds := effectiveDay_bounds day
  have yearBounds := civil_year_bounds (Int.le_trans (by decide : -2147483648 ≤ minExactDay) bounds.1)
    bounds.2
  rw [decodeWord_effective, encodeWord_mod (CivilDate.toEpochDay?_ofEpochDay _) (encode_guard yearBounds)]
  rw [effectiveDay, BitVec.ofInt_add, BitVec.ofInt_toInt]
  split <;> simp

end Silmaril.Proofs.Numeric.BenJoffeFast64Int32
