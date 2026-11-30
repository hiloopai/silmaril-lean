module

public import Silmaril.Numeric.Gregorian.Joffe.Defs
import Silmaril.Proofs.Numeric.Gregorian.Joffe.Arithmetic
import Silmaril.Numeric.Gregorian.Thms

/-! C++20 word refinements for the two pinned Joffe decoders and shared inverse. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.Joffe

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.Joffe
open Silmaril.Numeric.Gregorian.Joffe.Internal

private abbrev Fits (x : Int) : Prop := 0 ≤ x ∧ x < 4294967296

private theorem unsignedValue (x : Int) : ((UInt32.ofInt x).toNat : Int) = x % 4294967296 := by
  unfold UInt32.ofInt
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]
  · exact Int.toNat_of_nonneg (by omega)
  · omega

private theorem unsignedExact {x : Int} (h : Fits x) : ((UInt32.ofInt x).toNat : Int) = x := by
  rw [unsignedValue, Int.emod_eq_of_lt h.1 h.2]

private theorem unsignedToNat {x : Int} (h : Fits x) : (UInt32.ofInt x).toNat = x.toNat := by
  rw [← Int.ofNat_inj, unsignedExact h, Int.toNat_of_nonneg h.1]

private theorem unsignedBits (x : Int) : (UInt32.ofInt x).toBitVec = BitVec.ofInt 32 x := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toNat_toBitVec, ← Int.ofNat_inj, unsignedValue, BitVec.toNat_ofInt]
  exact (Int.toNat_of_nonneg (by omega)).symm

private theorem signedToUnsigned (x : Int) : (Int32.ofInt x).toUInt32 = UInt32.ofInt x := by
  apply UInt32.toBitVec_inj.mp
  rw [Int32.toBitVec_toUInt32, Int32.toBitVec_ofInt, unsignedBits]

private theorem unsignedToSigned (x : Int) : (UInt32.ofInt x).toInt32 = Int32.ofInt x := by
  apply Int32.toBitVec_inj.mp
  rw [UInt32.toBitVec_toInt32, Int32.toBitVec_ofInt, unsignedBits]

private theorem signedExact {x : Int} (lo : -2147483648 ≤ x) (hi : x < 2147483648) :
    (Int32.ofInt x).toInt = x := by
  rw [Int32.toInt_ofInt]
  exact Int.bmod_eq_of_le lo hi

private theorem wideToUnsigned (x : Int) : (Int64.ofInt x).toUInt64.toUInt32 = UInt32.ofInt x := by
  apply UInt32.toNat_inj.mp
  rw [← UInt32.toNat_toBitVec, UInt64.toBitVec_toUInt32, Int64.toBitVec_toUInt64,
    Int64.toBitVec_ofInt, BitVec.toNat_setWidth, BitVec.toNat_ofInt, ← Int.ofNat_inj,
    Int.natCast_emod, Int.toNat_of_nonneg (by omega), unsignedValue]
  change (x % 18446744073709551616) % 4294967296 = x % 4294967296
  omega

private theorem wordSub (a b : Int) : UInt32.ofInt a - UInt32.ofInt b = UInt32.ofInt (a - b) := by
  rw [UInt32.sub_eq_add_neg, Int.sub_eq_add_neg, UInt32.ofInt_add, UInt32.ofInt_neg]

private theorem wordDiv {a b : Int} (ha : Fits a) (hb : Fits b) :
    UInt32.ofInt a / UInt32.ofInt b = UInt32.ofInt (a / b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_div, ← Int.ofNat_inj, Int.natCast_ediv, unsignedExact ha, unsignedExact hb,
    unsignedExact ⟨Int.ediv_nonneg ha.1 hb.1, Int.lt_of_le_of_lt (Int.ediv_le_self b ha.1) ha.2⟩]

private theorem wordMod {a b : Int} (ha : Fits a) (hb : Fits b) (pos : 0 < b) :
    UInt32.ofInt a % UInt32.ofInt b = UInt32.ofInt (a % b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, ← Int.ofNat_inj, Int.natCast_emod, unsignedExact ha, unsignedExact hb,
    unsignedExact ⟨Int.emod_nonneg a (by omega), Int.lt_trans (Int.emod_lt_of_pos a pos) hb.2⟩]

private theorem wordLe {a b : Int} (ha : Fits a) (hb : Fits b) :
    UInt32.ofInt a ≤ UInt32.ofInt b ↔ a ≤ b := by
  rw [UInt32.le_iff_toNat_le, ← Int.ofNat_le, unsignedExact ha, unsignedExact hb]

private theorem wordShiftRight {a : Int} (ha : Fits a) {k : Nat} (hk : k < 32) :
    UInt32.ofInt a >>> UInt32.ofNat k = UInt32.ofInt (a / (2 : Nat)^k) := by
  have hdiv : Fits (a / (2 : Nat)^k) :=
    ⟨Int.ediv_nonneg ha.1 (Int.pow_nonneg (by decide)), Int.lt_of_le_of_lt (Int.ediv_le_self _ ha.1) ha.2⟩
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' (Nat.lt_trans hk (by decide : 32 < UInt32.size)),
    Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow, ← Int.ofNat_inj, Int.natCast_ediv,
    unsignedExact ha, unsignedExact hdiv, Int.natCast_pow]

-- In the source, `~3` is converted from signed int to uint32_t before the AND.
private theorem clearLowTwo (c : UInt32) : c &&& (~~~(3 : UInt32)) = (c >>> 2) * 4 := by
  have mask : c &&& (~~~(3 : UInt32)) = (c >>> 2) <<< 2 := by
    apply UInt32.toBitVec_inj.mp
    change (c.toBitVec &&& ~~~(3 : BitVec 32)) = (c.toBitVec >>> (2 : Nat)) <<< (2 : Nat)
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have bits : (3 : BitVec 32).getLsbD i = decide (i < 2) := by
      change (BitVec.ofNat 32 (2^2 - 1)).getLsbD i = _
      rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      simp only [hi, decide_true, Bool.true_and]
    rw [bits]
    by_cases h : i < 2
    · simp only [h, hi, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
    · simp only [h, hi, decide_false, decide_true, Bool.not_false, Bool.and_true, Bool.true_and,
        show 2 + (i - 2) = i by omega]
  apply UInt32.toNat_inj.mp
  rw [mask, UInt32.toNat_shiftLeft, UInt32.toNat_mul]
  change ((c >>> 2).toNat <<< 2) % 4294967296 = ((c >>> 2).toNat * 4) % 4294967296
  rw [Nat.shiftLeft_eq]

private theorem julianMapWord_refines {q : Int} (lo : 0 ≤ q) (hi : q ≤ 4294879103) :
    let f := julianMap q
    julianMapWord (UInt32.ofInt q) =
      ⟨UInt32.ofInt f.years, UInt32.ofInt f.bump, UInt32.ofInt f.month, UInt32.ofInt f.day⟩ ∧
      0 ≤ f.years ∧ f.years ≤ 3000000 ∧ 0 ≤ f.bump ∧ f.bump ≤ 1 ∧ Fits f.month ∧ Fits f.day := by
  let c := q / 146097
  let j := q - 4 * (c / 4) + 4 * c
  let r := j % 1461 / 4
  let n := 2141 * r + 197913
  have qFits : Fits q := ⟨lo, by omega⟩
  have cFits : Fits c := by dsimp [c]; omega
  have jFits : Fits j := by dsimp [j, c]; omega
  have remFits : Fits (j % 1461) := by omega
  have rFits : Fits r := by dsimp [r]; omega
  have nFits : Fits n := by dsimp [n, r]; omega
  have monthFits : Fits (n / 65536) := by dsimp [n, r]; omega
  have lowFits : Fits (n % 65536) := by omega
  have shift : UInt32.ofInt c >>> 2 = UInt32.ofInt (c / 4) := wordShiftRight cFits (by decide : 2 < 32)
  have cq : UInt32.ofInt q / 146097 = UInt32.ofInt c := wordDiv (b := 146097) qFits (by decide)
  have jq : UInt32.ofInt q - (UInt32.ofInt c &&& (~~~(3 : UInt32))) + UInt32.ofInt c * 4 =
      UInt32.ofInt j := by
    rw [clearLowTwo, shift]
    change UInt32.ofInt q - UInt32.ofInt (c / 4) * UInt32.ofInt 4 + UInt32.ofInt c * UInt32.ofInt 4 = _
    rw [← UInt32.ofInt_mul, ← UInt32.ofInt_mul, wordSub, ← UInt32.ofInt_add]
    congr 1
    dsimp [j]
    omega
  have year : UInt32.ofInt j / 1461 = UInt32.ofInt (j / 1461) := wordDiv (b := 1461) jFits (by decide)
  have rem : UInt32.ofInt j % 1461 = UInt32.ofInt (j % 1461) := wordMod (b := 1461) jFits (by decide) (by decide)
  have ordinal : UInt32.ofInt (j % 1461) / 4 = UInt32.ofInt r := wordDiv (b := 4) remFits (by decide)
  have numerator : UInt32.ofInt r * 2141 + 197913 = UInt32.ofInt n := by
    change UInt32.ofInt r * UInt32.ofInt 2141 + UInt32.ofInt 197913 = _
    rw [← UInt32.ofInt_mul, ← UInt32.ofInt_add, Int.mul_comm]
  have month : UInt32.ofInt n / 65536 = UInt32.ofInt (n / 65536) := wordDiv (b := 65536) nFits (by decide)
  have low : UInt32.ofInt n % 65536 = UInt32.ofInt (n % 65536) := wordMod (b := 65536) nFits (by decide) (by decide)
  have day : UInt32.ofInt (n % 65536) / 2141 = UInt32.ofInt (n % 65536 / 2141) := wordDiv (b := 2141) lowFits (by decide)
  have early : (306 : UInt32) ≤ UInt32.ofInt r ↔ 306 ≤ r := wordLe (a := 306) (by decide) rFits
  simp only [julianMapWord, cq, jq, year, rem, ordinal, numerator, month, low, day, ge_iff_le, early]
  have shape : julianMap q = if 306 ≤ r then
      ⟨j / 1461, 1, n / 65536 - 12, n % 65536 / 2141 + 1⟩ else
      ⟨j / 1461, 0, n / 65536, n % 65536 / 2141 + 1⟩ := rfl
  rw [shape]
  have yearBounds : 0 ≤ j / 1461 ∧ j / 1461 ≤ 3000000 := by omega
  have dayFits : Fits (n % 65536 / 2141 + 1) := by omega
  have sameDay : UInt32.ofInt (n % 65536 / 2141) + 1 = UInt32.ofInt (n % 65536 / 2141 + 1) :=
    (UInt32.ofInt_add _ 1).symm
  have sameMonth : UInt32.ofInt (n / 65536) - 12 = UInt32.ofInt (n / 65536 - 12) := wordSub _ 12
  by_cases h : 306 ≤ r
  · have bumpedFits : Fits (n / 65536 - 12) := by dsimp [n]; omega
    simp only [h, ite_true, sameMonth, sameDay]
    exact ⟨rfl, yearBounds.1, yearBounds.2, by decide, by decide, bumpedFits, dayFits⟩
  · simp only [h, ite_false, sameDay]
    exact ⟨rfl, yearBounds.1, yearBounds.2, by decide, by decide, monthFits, dayFits⟩

theorem article1Word_eq (day : Int32) (lo : -12699422 ≤ day.toInt) (hi : day.toInt ≤ 1061020353) :
    article1Word day = article1 day.toInt := by
  let d0 := day.toInt + 12699422
  let q := 4 * d0 + 3
  let f := julianMap q
  have input : day.toUInt32 = UInt32.ofInt day.toInt := by
    rw [← signedToUnsigned, Int32.ofInt_toInt]
  have normalized : (day.toUInt32 + 12699422) * 4 + 3 = UInt32.ofInt q := by
    rw [input]
    change (UInt32.ofInt day.toInt + UInt32.ofInt 12699422) * UInt32.ofInt 4 + UInt32.ofInt 3 = _
    rw [← UInt32.ofInt_add, ← UInt32.ofInt_mul, ← UInt32.ofInt_add, Int.mul_comm]
  obtain ⟨fields, ylo, yhi, blo, bhi, month, dom⟩ := julianMapWord_refines (q := q)
    (by dsimp [q, d0]; omega) (by dsimp [q, d0]; omega)
  have year : (UInt32.ofInt f.years - 32800 + UInt32.ofInt f.bump).toInt32.toInt =
      f.years - 32800 + f.bump := by
    change (UInt32.ofInt f.years - UInt32.ofInt 32800 + UInt32.ofInt f.bump).toInt32.toInt = _
    rw [wordSub, ← UInt32.ofInt_add, unsignedToSigned]
    change 0 ≤ f.years at ylo
    change f.years ≤ 3000000 at yhi
    change 0 ≤ f.bump at blo
    change f.bump ≤ 1 at bhi
    exact signedExact (by omega) (by omega)
  unfold article1Word article1
  dsimp only
  rw [normalized, fields]
  change CivilDate.mk _ _ _ = CivilDate.mk _ _ _
  rw [year, unsignedToNat month, unsignedToNat dom]

theorem article2Word_eq (day : Int32) : article2Word day = article2 day.toInt := by
  let u := day.toInt + 2147483648
  let b := u / 1048576
  let days := u - 1022679 * b
  let q := 4 * days + 524943
  let f := julianMap q
  have lo : -2147483648 ≤ day.toInt := day.le_toInt
  have hi : day.toInt ≤ 2147483647 := day.toInt_le
  obtain ⟨_, bLo, bHi, _, _, _, daysLo, daysHi⟩ := bucket_bounds day.toInt lo hi
  have uFits : Fits u := by dsimp [u]; omega
  have signedSum : (day.toInt64 + 2147483648).toInt = u := by
    rw [Int64.toInt_add, Int32.toInt_toInt64]
    change u.bmod 18446744073709551616 = u
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have normalized : (day.toInt64 + 2147483648).toUInt64.toUInt32 = UInt32.ofInt u := by
    rw [← wideToUnsigned, ← signedSum, Int64.ofInt_toInt]
  have bucket : UInt32.ofInt u >>> 20 = UInt32.ofInt b := wordShiftRight uFits (by decide : 20 < 32)
  have quarter : (UInt32.ofInt u - 1022679 * UInt32.ofInt b) * 4 + 524943 = UInt32.ofInt q := by
    change (UInt32.ofInt u - UInt32.ofInt 1022679 * UInt32.ofInt b) * UInt32.ofInt 4 +
      UInt32.ofInt 524943 = _
    rw [← UInt32.ofInt_mul, wordSub, ← UInt32.ofInt_mul, ← UInt32.ofInt_add, Int.mul_comm _ 4]
  obtain ⟨fields, ylo, yhi, carryLo, carryHi, month, dom⟩ := julianMapWord_refines (q := q)
    (by dsimp only [q, days, b, u]; omega) (by dsimp only [q, days, b, u]; omega)
  have year : (UInt32.ofInt f.years + UInt32.ofInt b * 2800 + UInt32.ofInt f.bump - 5878000).toInt32.toInt =
      f.years + 2800 * b + f.bump - 5878000 := by
    change (UInt32.ofInt f.years + UInt32.ofInt b * UInt32.ofInt 2800 + UInt32.ofInt f.bump -
      UInt32.ofInt 5878000).toInt32.toInt = _
    rw [← UInt32.ofInt_mul, ← UInt32.ofInt_add, ← UInt32.ofInt_add, wordSub, unsignedToSigned,
      Int.mul_comm b]
    change 0 ≤ f.years at ylo
    change f.years ≤ 3000000 at yhi
    change 0 ≤ f.bump at carryLo
    change f.bump ≤ 1 at carryHi
    change 0 ≤ b at bLo
    change b ≤ 4095 at bHi
    exact signedExact (by omega) (by omega)
  unfold article2Word article2
  dsimp only
  rw [normalized, bucket, quarter, fields]
  change CivilDate.mk _ _ _ = CivilDate.mk _ _ _
  rw [year, unsignedToNat month, unsignedToNat dom]

private theorem uint32_as_int (w : UInt32) : w = UInt32.ofInt (w.toNat : Int) := by
  have h : Fits (w.toNat : Int) := ⟨by omega, Int.ofNat_lt.mpr w.toNat_lt⟩
  apply UInt32.toNat_inj.mp
  rw [unsignedToNat h, Int.toNat_natCast]

private theorem biasedYear_bounds (y : Int) (early : Prop) [Decidable early]
    (lo : -5880000 < y) (hi : y < 6000000) :
    Fits (y + 5880000 - (if early then 1 else 0)) := by
  by_cases h : early <;> simp only [h, ite_true, ite_false] <;> omega

private theorem sourceBias (year : Int32) (lo : -5880000 < year.toInt) (hi : year.toInt < 6000000) :
    (year + 5880000).toUInt32 = UInt32.ofInt (year.toInt + 5880000) := by
  have exactBias : (year + 5880000).toInt = year.toInt + 5880000 := by
    have bits : year + 5880000 = Int32.ofInt (year.toInt + 5880000) := by
      rw [Int32.ofInt_add, Int32.ofInt_toInt]
      rfl
    rw [bits]
    exact signedExact (by omega) (by omega)
  rw [← Int32.ofInt_toInt (year + 5880000), exactBias, signedToUnsigned]

theorem encodeWord_eq (year : Int32) (month day : UInt32) {epochDay : Int}
    (h : (⟨year.toInt, month.toNat, day.toNat⟩ : CivilDate).toEpochDay? = some epochDay)
    (lo : -2147483648 ≤ epochDay) (hi : epochDay ≤ 2147483647) :
    (encodeWord year month day).toInt = epochDay := by
  let m : Int := month.toNat
  let date : CivilDate := ⟨year.toInt, month.toNat, day.toNat⟩
  let y := year.toInt + 5880000 - (if m ≤ 2 then 1 else 0)
  let c := y / 100
  let shift : Int := if m ≤ 2 then 8829 else -2919
  let numerator := 979 * m + shift
  have date_eq := CivilDate.ofEpochDay_toEpochDay? h
  have year_eq : (CivilDate.ofEpochDay epochDay).year = year.toInt := congrArg CivilDate.year date_eq
  have yearBracket := CivilDate.ofEpochDay_year_eq_iff.mp year_eq
  simp only [yearStart] at yearBracket
  have yearBounds : -5880000 < year.toInt ∧ year.toInt < 6000000 := by omega
  have valid := CivilDate.ofEpochDay_valid epochDay
  rw [date_eq] at valid
  obtain ⟨mlo, mhi, _, _⟩ := valid
  change 1 ≤ month.toNat at mlo
  change month.toNat ≤ 12 at mhi
  have isEarly : month ≤ 2 ↔ m ≤ 2 := by
    rw [UInt32.le_iff_toNat_le]
    change month.toNat ≤ 2 ↔ (month.toNat : Int) ≤ 2
    omega
  have shiftBits : (if month ≤ 2 then (8829 : Int32) else -2919) = Int32.ofInt shift := by
    by_cases early : m ≤ 2 <;> simp only [shift, isEarly, early, ite_true, ite_false] <;> rfl
  -- The signed year addition fits Int32 before its conversion to UInt32.
  have biasedYear : (year + 5880000).toUInt32 - (if month ≤ 2 then 1 else 0) = UInt32.ofInt y := by
    rw [sourceBias year yearBounds.1 yearBounds.2]
    have carry : (if month ≤ 2 then (1 : UInt32) else 0) =
        UInt32.ofInt (if m ≤ 2 then 1 else 0) := by
      by_cases early : m ≤ 2 <;> simp only [isEarly, early, ite_true, ite_false] <;> rfl
    rw [carry, wordSub]
  have yFits : Fits y := biasedYear_bounds year.toInt (m ≤ 2) yearBounds.1 yearBounds.2
  have cFits : Fits c := ⟨Int.ediv_nonneg yFits.1 (by decide),
    Int.lt_of_le_of_lt (Int.ediv_le_self 100 yFits.1) yFits.2⟩
  have century : UInt32.ofInt y / 100 = UInt32.ofInt c := wordDiv (b := 100) yFits (by decide)
  have yearDiv : UInt32.ofInt y / 4 = UInt32.ofInt (y / 4) := wordDiv (b := 4) yFits (by decide)
  have centuryDiv : UInt32.ofInt c / 4 = UInt32.ofInt (c / 4) := wordDiv (b := 4) cFits (by decide)
  have monthCast : month.toInt32 = Int32.ofInt m := by
    rw [show month = UInt32.ofInt m from uint32_as_int month, unsignedToSigned]
  have mLower : 1 ≤ m := by dsimp [m]; omega
  have mUpper : m ≤ 12 := by dsimp [m]; omega
  have numBounds : 0 ≤ numerator ∧ numerator < 12000 := by
    dsimp only [numerator, shift]
    by_cases early : m ≤ 2 <;> simp only [early, ite_true, ite_false] <;> omega
  have monthMulSafe : (979 * month.toInt32).toInt = 979 * m := by
    rw [monthCast]
    change (Int32.ofInt 979 * Int32.ofInt m).toInt = _
    rw [← Int32.ofInt_mul]
    exact signedExact (by omega) (by omega)
  have shiftLo : -2147483648 ≤ shift := by dsimp only [shift]; omega
  have shiftHi : shift < 2147483648 := by dsimp only [shift]; omega
  have monthAddSafe : (979 * month.toInt32 + (if month ≤ 2 then (8829 : Int32) else -2919)).toInt =
      numerator := by
    rw [Int32.toInt_add, monthMulSafe, shiftBits, signedExact shiftLo shiftHi]
    change numerator.bmod 4294967296 = numerator
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have monthDiv : (979 * month.toInt32 + (if month ≤ 2 then (8829 : Int32) else -2919)).toUInt32 / 32 =
      UInt32.ofInt (numerator / 32) := by
    rw [← Int32.ofInt_toInt (979 * month.toInt32 + (if month ≤ 2 then (8829 : Int32) else -2919)),
      monthAddSafe, signedToUnsigned]
    exact wordDiv (b := 32) ⟨numBounds.1, by omega⟩ (by decide)
  have dayBits : day = UInt32.ofInt (day.toNat : Int) := uint32_as_int day
  -- The year-day sum may wrap before the final subtraction. The entire
  -- addition/subtraction chain takes place in the same residue ring.
  unfold encodeWord
  dsimp only
  rw [biasedYear, century, yearDiv, centuryDiv, monthDiv]
  conv => lhs; rw [dayBits]
  change ((UInt32.ofInt y * UInt32.ofInt 365 + UInt32.ofInt (y / 4) - UInt32.ofInt c +
      UInt32.ofInt (c / 4) + UInt32.ofInt (numerator / 32) + UInt32.ofInt (day.toNat : Int) -
      UInt32.ofInt 2148345369).toInt32).toInt = _
  rw [← UInt32.ofInt_mul, ← UInt32.ofInt_add, wordSub, ← UInt32.ofInt_add, ← UInt32.ofInt_add,
    ← UInt32.ofInt_add, wordSub, unsignedToSigned]
  have natEarly : month.toNat ≤ 2 ↔ m ≤ 2 := by dsimp [m]; omega
  have formula : encode date = y * 365 + y / 4 - c + c / 4 + numerator / 32 + day.toNat - 2148345369 := by
    simp only [encode, date, natEarly]
    rfl
  rw [← formula, encode_eq h]
  exact signedExact lo (by omega)

end Silmaril.Proofs.Numeric.Gregorian.Joffe
