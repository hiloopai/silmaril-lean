module

public import Silmaril.Numeric.Gregorian.JoffeBuckets.Defs
import Silmaril.Numeric.Gregorian.Joffe.Thms
import Silmaril.Numeric.Gregorian.AlgorithmBridge.Thms

/-! Reuse Article 1 at the March coordinate, including its unsigned Julian Map. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.JoffeBuckets

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.JoffeBuckets.Internal
open Silmaril.Numeric.Gregorian.Joffe.Internal

theorem march_eq (day eras : Int) :
    march (day + 719468 + 146097 * eras) (400 * eras) = CivilDate.ofEpochDay day := by
  let days := day + 719468 + 146097 * eras
  let f := julianMap (4 * days + 3)
  have coord : days - 12699422 = day + 146097 * (eras - 82) := by dsimp [days]; omega
  have h := Joffe.article1_eq_ofEpochDay (days - 12699422)
  unfold Joffe.article1 at h
  dsimp only at h
  rw [show days - 12699422 + 12699422 = days by omega, coord, CivilDate.ofEpochDay_shift400] at h
  change CivilDate.mk (f.years - 400 * eras + f.bump) _ _ = _
  have hy := congrArg CivilDate.year h
  have hm := congrArg CivilDate.month h
  have hd := congrArg CivilDate.day h
  change f.years - 32800 + f.bump = (CivilDate.ofEpochDay day).year + 400 * (eras - 82) at hy
  exact CivilDate.ext (by dsimp only; omega) hm hd

theorem unsignedValue (x : Int) : ((UInt32.ofInt x).toNat : Int) = x % 4294967296 := by
  unfold UInt32.ofInt
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]
  · exact Int.toNat_of_nonneg (by omega)
  · omega

private theorem unsignedBits (x : Int) : (UInt32.ofInt x).toBitVec = BitVec.ofInt 32 x := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toNat_toBitVec, ← Int.ofNat_inj, unsignedValue, BitVec.toNat_ofInt]
  exact (Int.toNat_of_nonneg (by omega)).symm

theorem signedToUnsigned (w : Int32) : w.toUInt32 = UInt32.ofInt w.toInt := by
  apply UInt32.toBitVec_inj.mp
  rw [Int32.toBitVec_toUInt32, unsignedBits, ← Int32.toBitVec_ofInt, Int32.ofInt_toInt]

private theorem unsignedToSigned (x : Int) : (UInt32.ofInt x).toInt32 = Int32.ofInt x := by
  apply Int32.toBitVec_inj.mp
  rw [UInt32.toBitVec_toInt32, Int32.toBitVec_ofInt, unsignedBits]

theorem wideToUnsigned (x : Int) : (Int64.ofInt x).toUInt64.toUInt32 = UInt32.ofInt x := by
  apply UInt32.toNat_inj.mp
  rw [← UInt32.toNat_toBitVec, UInt64.toBitVec_toUInt32, Int64.toBitVec_toUInt64,
    Int64.toBitVec_ofInt, BitVec.toNat_setWidth, BitVec.toNat_ofInt, ← Int.ofNat_inj,
    Int.natCast_emod, Int.toNat_of_nonneg (by omega), unsignedValue]
  change (x % 18446744073709551616) % 4294967296 = x % 4294967296
  omega

theorem signedExact {x : Int} (lo : -2147483648 ≤ x) (hi : x < 2147483648) :
    (Int32.ofInt x).toInt = x := by
  rw [Int32.toInt_ofInt]
  exact Int.bmod_eq_of_le lo hi

theorem wordSub (a b : Int) : UInt32.ofInt a - UInt32.ofInt b = UInt32.ofInt (a - b) := by
  rw [UInt32.sub_eq_add_neg, Int.sub_eq_add_neg, UInt32.ofInt_add, UInt32.ofInt_neg]

theorem shiftValue (a : Int) (k : Fin 32) :
    (((UInt32.ofInt a >>> UInt32.ofNat k.val).toNat) : Int) =
      (a % 4294967296) / 2 ^ k.val := by
  rw [UInt32.toNat_shiftRight,
    UInt32.toNat_ofNat_of_lt' (Nat.lt_trans k.isLt (by decide : 32 < UInt32.size)),
    Nat.mod_eq_of_lt k.isLt, Nat.shiftRight_eq_div_pow, Int.natCast_ediv, unsignedValue,
    Int.natCast_pow]
  rfl

theorem wordOfValue (w : UInt32) : UInt32.ofInt (w.toNat : Int) = w := by
  apply UInt32.toNat_inj.mp
  rw [← Int.ofNat_inj, unsignedValue, Int.emod_eq_of_lt (by omega)]
  exact Int.ofNat_lt.mpr w.toNat_lt

-- Changing the year displacement preserves the month/day observations of Article 1.
theorem marchWord_refines (days shift : Int)
    (lo : 0 ≤ days) (hi : days ≤ 1073719775) (slo : -10000000 ≤ shift)
    (shi : shift ≤ 10000000) :
    let f := julianMapWord (UInt32.ofInt (4 * days + 3))
    observeWord f (f.years - UInt32.ofInt shift + f.bump) = march days shift := by
  let w := Int32.ofInt (days - 12699422)
  let f := julianMapWord (UInt32.ofInt (4 * days + 3))
  let z := julianMap (4 * days + 3)
  have hw : w.toInt = days - 12699422 := signedExact (by omega) (by omega)
  have h := Joffe.article1Word_eq_article1 w (by rw [hw]; omega) (by rw [hw]; omega)
  have quarter : (w.toUInt32 + 12699422) * 4 + 3 = UInt32.ofInt (4 * days + 3) := by
    rw [signedToUnsigned, hw]
    change (UInt32.ofInt _ + UInt32.ofInt 12699422) * UInt32.ofInt 4 + UInt32.ofInt 3 = _
    rw [← UInt32.ofInt_add, ← UInt32.ofInt_mul, ← UInt32.ofInt_add]
    congr 1
    omega
  unfold Joffe.article1Word Joffe.article1 at h
  dsimp only at h
  rw [quarter, hw, show days - 12699422 + 12699422 = days by omega] at h
  have year := congrArg CivilDate.year h
  change (f.years - 32800 + f.bump).toInt32.toInt = z.years - 32800 + z.bump at year
  have base : f.years - 32800 + f.bump = UInt32.ofInt (z.years - 32800 + z.bump) := by
    rw [← year, ← signedToUnsigned, UInt32.toUInt32_toInt32]
  have rawYear : f.years - UInt32.ofInt shift + f.bump =
      UInt32.ofInt (z.years - shift + z.bump) := by
    calc
      _ = (f.years - 32800 + f.bump) + (UInt32.ofInt 32800 - UInt32.ofInt shift) := by
        change _ = (f.years - UInt32.ofInt 32800 + f.bump) + _
        simp only [UInt32.sub_eq_add_neg]
        calc
          _ = (f.years + -UInt32.ofInt shift + f.bump) +
              (-UInt32.ofInt 32800 + UInt32.ofInt 32800) := by
            have cancel : -UInt32.ofInt 32800 + UInt32.ofInt 32800 = 0 := by decide
            rw [cancel, UInt32.add_zero]
          _ = _ := by ac_rfl
      _ = _ := by rw [base, wordSub, ← UInt32.ofInt_add]; congr 1; omega
  have bounds : 0 ≤ z.years ∧ z.years ≤ 3000000 ∧ 0 ≤ z.bump ∧ z.bump ≤ 1 := by
    dsimp only [z, julianMap]
    split <;> (dsimp only; omega)
  change CivilDate.mk (f.years - UInt32.ofInt shift + f.bump).toInt32.toInt _ _ = _
  apply CivilDate.ext
  · change (f.years - UInt32.ofInt shift + f.bump).toInt32.toInt = z.years - shift + z.bump
    rw [rawYear, unsignedToSigned]
    exact signedExact (by omega) (by omega)
  · have hm := congrArg CivilDate.month h
    exact hm
  · have hd := congrArg CivilDate.day h
    exact hd

end Silmaril.Proofs.Numeric.Gregorian.JoffeBuckets
