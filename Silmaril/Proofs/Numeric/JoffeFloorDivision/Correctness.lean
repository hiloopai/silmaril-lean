module

public import Silmaril.Numeric.JoffeFloorDivision.Defs
import Init.Data.BitVec.Bitblast
import Init.Omega

public section

namespace Silmaril.Proofs.Numeric.JoffeFloorDivision

open Silmaril.Numeric.JoffeFloorDivision

-- Scale the floor interval by the positive radix and use integrality at its upper edge.
private theorem reciprocalBounds {d radix x y : Int} (hd : 0 < d) (hr : 0 < radix)
    (lo : 0 ≤ d * y - radix * x) (hi : d * y - radix * x < radix) :
    (x / d) * radix ≤ y ∧ y < (x / d) * radix + radix ∧
      (0 < d * y - radix * x → (x / d) * radix < y) := by
  let q := x / d
  change q * radix ≤ y ∧ y < q * radix + radix ∧
    (0 < d * y - radix * x → q * radix < y)
  have lower : q * d ≤ x := Int.ediv_mul_le x (by omega)
  have upper : x + 1 ≤ q * d + d :=
    Int.add_one_le_iff.mpr ((Int.ediv_eq_iff_of_pos hd).mp (rfl : x / d = q)).2
  have lowerScaled := Int.mul_le_mul_of_nonneg_left lower (Int.le_of_lt hr)
  have upperScaled := Int.mul_le_mul_of_nonneg_left upper (Int.le_of_lt hr)
  rw [Int.mul_add, Int.mul_one, Int.mul_add] at upperScaled
  have commute : d * (q * radix) = radix * (q * d) := by ac_rfl
  refine ⟨Int.le_of_mul_le_mul_left ?_ hd, Int.lt_of_mul_lt_mul_left ?_ (Int.le_of_lt hd), ?_⟩
  · rw [commute]
    omega
  · rw [Int.mul_add, commute, Int.mul_comm d radix]
    omega
  · intro strict
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hd)
    rw [commute]
    omega

theorem ediv_eq_of_scaled_error {d radix x y : Int} (hd : 0 < d) (hr : 0 < radix)
    (lo : 0 ≤ d * y - radix * x) (hi : d * y - radix * x < radix) :
    y / radix = x / d := by
  obtain ⟨lower, upper, _⟩ := reciprocalBounds hd hr lo hi
  exact (Int.ediv_eq_iff_of_pos hr).2 ⟨lower, upper⟩

private theorem bounds64 (x : BitVec 64) :
    -9223372036854775808 ≤ x.toInt ∧ x.toInt < 9223372036854775808 :=
  ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

private theorem bmod64 {x : Int} (lo : -9223372036854775808 ≤ x)
    (hi : x < 9223372036854775808) : x.bmod (2 ^ 64) = x :=
  Int.bmod_eq_of_le lo hi

private theorem bmod128 {x : Int} (lo : -(2 : Int) ^ 127 ≤ x)
    (hi : x < (2 : Int) ^ 127) : x.bmod (2 ^ 128) = x :=
  Int.bmod_eq_of_le lo hi

private theorem narrow64 (x : BitVec 128) :
    (x.setWidth 64).toInt = x.toInt.bmod (2 ^ 64) := by
  rw [← BitVec.signExtend_eq_setWidth_of_le x (by decide), BitVec.signExtend, BitVec.toInt_ofInt]

private theorem wideMul (x y : BitVec 64) :
    (x.signExtend 128 * y.signExtend 128).toInt = x.toInt * y.toInt := by
  rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_signExtend_of_le (by decide), bmod128]
  · have := BitVec.le_toInt_mul_toInt (x := x) (y := y)
    omega
  · have := BitVec.toInt_mul_toInt_le (x := x) (y := y)
    omega

private theorem asr {w : Nat} (x : BitVec w) (n : Nat) :
    (x.sshiftRight n).toInt = x.toInt / (2 : Int) ^ n := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, Int.natCast_pow]; rfl

private theorem mask (x : BitVec 64) :
    (x.sshiftRight 63).toInt = if x.toInt < 0 then -1 else 0 := by
  have := bounds64 x
  rw [asr]
  split <;> omega

private theorem unsignedSign (x : BitVec 64) :
    (x.ushiftRight 63).toInt = if x.toInt < 0 then 1 else 0 := by
  change (x >>> (63 : Nat)).toInt = _
  rw [BitVec.toInt_ushiftRight_of_lt (by decide), Nat.shiftRight_eq_div_pow, Int.natCast_ediv,
    ← BitVec.toInt_emod_two_pow x]
  have := bounds64 x
  split <;> omega

private theorem truncCorrection (x : Int) :
    x.tdiv 86400 = x / 86400 + (if x.tmod 86400 < 0 then 1 else 0) := by
  simp only [Int.tdiv_eq_ediv, Int.tmod_eq_emod, Int.dvd_iff_emod_eq_zero, show Int.sign 86400 = 1 by decide]
  have lo := Int.emod_nonneg x (by decide : (86400 : Int) ≠ 0)
  have hi := Int.emod_lt_of_pos x (by decide : (0 : Int) < 86400)
  split <;> split <;> omega

theorem truncated_eq (x : BitVec 64) :
    (truncated x).toInt = x.toInt.tdiv 86400 := by
  rw [truncated, BitVec.toInt_sdiv_of_ne_or_ne]
  · rfl
  · exact Or.inr (by decide)

theorem truncatedMulShift_eq (x : BitVec 64) :
    (truncatedMulShift x).toInt = x.toInt.tdiv 86400 := by
  have hx := bounds64 x
  unfold truncatedMulShift
  simp only [BitVec.toInt_add, narrow64, BitVec.toInt_sshiftRight, wideMul,
    Int.shiftRight_eq_div_pow, unsignedSign]
  change (((x.toInt * 1749024623285053783 / 151115727451828646838272).bmod (2^64)) +
    (if x.toInt < 0 then 1 else 0)).bmod (2^64) = x.toInt.tdiv 86400
  by_cases neg : x.toInt < 0
  · -- The positive magnitude is strictly above its lower quotient boundary.
    let n := -x.toInt
    let y := n * 1749024623285053783
    have lo : 0 < 86400 * y - 151115727451828646838272 * n := by dsimp [y, n]; omega
    have hi : 86400 * y - 151115727451828646838272 * n < 151115727451828646838272 := by
      dsimp [y, n]
      omega
    obtain ⟨_, upper, strict⟩ := reciprocalBounds (by decide) (by decide) (Int.le_of_lt lo) hi
    have shift : (x.toInt * 1749024623285053783) / 151115727451828646838272 = -(n / 86400) - 1 := by
      rw [Int.ediv_eq_iff_of_pos (by decide)]
      have lower := strict lo
      dsimp [y, n] at lower upper ⊢
      omega
    rw [ite_eq_left neg, shift, bmod64 (x := -(n / 86400) - 1)
      (by dsimp [n]; omega) (by dsimp [n]; omega),
      bmod64 (by dsimp [n]; omega) (by dsimp [n]; omega)]
    have ht := Int.neg_tdiv x.toInt 86400
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at ht
    change n / 86400 = -(x.toInt.tdiv 86400) at ht
    omega
  · have shift : x.toInt * 1749024623285053783 / 151115727451828646838272 = x.toInt / 86400 :=
      ediv_eq_of_scaled_error (by decide) (by decide) (by omega) (by omega)
    simp only [ite_eq_right neg, shift, Int.add_zero, bmod64 (x := x.toInt / 86400)
      (by omega) (by omega), Int.tdiv_eq_ediv_of_nonneg (a := x.toInt) (by omega)]

private theorem remainderSign (x : Int) :
    x.tmod 86400 < 0 ↔ x < 0 ∧ x.tmod 86400 ≠ 0 := by
  simp only [Int.tmod_eq_emod, Int.dvd_iff_emod_eq_zero]
  have lo := Int.emod_nonneg x (by decide : (86400 : Int) ≠ 0)
  have hi := Int.emod_lt_of_pos x (by decide : (0 : Int) < 86400)
  split <;> omega

private theorem bitToInt (b : Bool) :
    (if b then (1 : BitVec 64) else 0).toInt = if b then 1 else 0 := by
  cases b <;> decide

private theorem correction {x : BitVec 64} {test : Bool}
    (ht : test = true ↔ x.toInt.tmod 86400 < 0) :
    (truncated x - (if test then 1 else 0)).toInt = x.toInt / 86400 := by
  have hx := bounds64 x
  simp only [BitVec.toInt_sub, truncated_eq, bitToInt]
  simp only [ht]
  rw [truncCorrection x.toInt, Int.add_sub_cancel]
  exact bmod64 (by omega) (by omega)

private theorem remainderCorrection_eq (x : BitVec 64) :
    (quotient .remainderCorrection x).toInt = x.toInt / 86400 := by
  apply correction
  change ((x.srem 86400).slt 0 : Prop) ↔ _
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_srem]
  rfl

private theorem productCorrection_eq (x : BitVec 64) :
    (quotient .productCorrection x).toInt = x.toInt / 86400 := by
  have hx := bounds64 x
  have prod : (truncated x * 86400).toInt = x.toInt.tdiv 86400 * 86400 := by
    rw [BitVec.toInt_mul, truncated_eq]
    change (x.toInt.tdiv 86400 * 86400).bmod (2 ^ 64) = _
    simp only [Int.tdiv_eq_ediv, Int.dvd_iff_emod_eq_zero, show Int.sign 86400 = 1 by decide]
    apply bmod64 <;> split <;> omega
  apply correction
  rw [BitVec.slt_iff_toInt_lt, prod, Int.tmod_def]
  omega

private theorem signedDivisorCorrection_eq (x : BitVec 64) :
    (quotient .signedDivisorCorrection x).toInt = x.toInt / 86400 := by
  have rem : (x.srem 86400).toInt = x.toInt.tmod 86400 := BitVec.toInt_srem ..
  have sign : (x ^^^ (86400 : BitVec 64)).slt 0 = decide (x.toInt < 0) := by
    change (x ^^^ (86400 : BitVec 64)).slt 0#64 = _
    rw [BitVec.slt_zero_eq_msb, BitVec.msb_xor]
    change (x.msb != false) = _
    rw [Bool.bne_false, BitVec.msb_eq_toInt]
  apply correction
  simp only [Bool.and_eq_true, bne_iff_ne, ← BitVec.toInt_ne, rem,
    show (0 : BitVec 64).toInt = 0 by decide, sign, decide_eq_true_eq, remainderSign, and_comm]

private theorem reflectedDiv (x : Int) :
    (-1 - x) / 86400 = -(x / 86400) - 1 := by omega

private theorem granlundMontgomery_eq (x : BitVec 64) :
    (quotient .granlundMontgomery x).toInt = x.toInt / 86400 := by
  have hx := bounds64 x
  have ht (v : BitVec 64) : (v.sdiv 86400).toInt = v.toInt.tdiv 86400 := truncated_eq v
  simp only [quotient, BitVec.toInt_sub, ht, BitVec.toInt_add,
    BitVec.slt_iff_toInt_lt, show (0 : BitVec 64).toInt = 0 by decide]
  split <;> rename_i h
  · change (((x.toInt + 1).bmod (2 ^ 64)).tdiv 86400 - 1).bmod (2 ^ 64) = _
    rw [bmod64 (x := x.toInt + 1) (by omega) (by omega)]
    have neg := Int.neg_tdiv (x.toInt + 1) 86400
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at neg
    have reflect : -(x.toInt + 1) = -1 - x.toInt := by omega
    rw [reflect, reflectedDiv] at neg
    rw [bmod64] <;> omega
  · change (((x.toInt + 0).bmod (2 ^ 64)).tdiv 86400 - 0).bmod (2 ^ 64) = _
    rw [Int.add_zero, bmod64 hx.1 hx.2, Int.tdiv_eq_ediv_of_nonneg (by omega),
      Int.sub_zero, bmod64] <;> omega

private theorem signSelected_eq (x : BitVec 64) :
    (quotient .signSelected x).toInt = x.toInt / 86400 := by
  have hx := bounds64 x
  have sign : x.toInt / (2 : Int) ^ 63 = _ := (asr x 63).symm.trans (mask x)
  simp only [quotient, narrow64, asr, wideMul, BitVec.toInt_add, sign]
  change (x.toInt * ((6996098493140215132 + (if x.toInt < 0 then -1 else 0)).bmod (2 ^ 64)) /
    604462909807314587353088).bmod (2 ^ 64) = x.toInt / 86400
  apply Eq.trans _ (bmod64 (x := x.toInt / 86400) (by omega) (by omega))
  congr 1
  split
  · change x.toInt * 6996098493140215131 / 604462909807314587353088 = x.toInt / 86400
    exact ediv_eq_of_scaled_error (by decide) (by decide) (by omega) (by omega)
  · change x.toInt * 6996098493140215132 / 604462909807314587353088 = x.toInt / 86400
    exact ediv_eq_of_scaled_error (by decide) (by decide) (by omega) (by omega)

private theorem xorProduct (a : BitVec 64) (hn : 0 ≤ a.toInt) :
    ((((a.setWidth 128) * 1749024623285053783).ushiftRight 77).setWidth 64).toInt =
      a.toInt / 86400 := by
  let m : BitVec 64 := 1749024623285053783
  have extendA : a.signExtend 128 = a.setWidth 128 :=
    BitVec.signExtend_eq_setWidth_of_msb_false (by simp [BitVec.msb_eq_toInt, Int.not_lt.mpr hn])
  have extendM : m.signExtend 128 = 1749024623285053783 := by decide
  let w := a.signExtend 128 * m.signExtend 128
  have hw : w.toInt = a.toInt * 1749024623285053783 := wideMul a m
  have shift : w.sshiftRight 77 = w >>> (77 : Nat) := by
    apply BitVec.sshiftRight_eq_of_msb_false
    rw [BitVec.msb_eq_toInt, hw]
    exact decide_eq_false (by omega)
  change (((a.setWidth 128 * 1749024623285053783) >>> (77 : Nat)).setWidth 64).toInt = _
  rw [← extendA, ← extendM]
  change ((w >>> (77 : Nat)).setWidth 64).toInt = _
  rw [← shift, narrow64, asr, hw]
  have ha := bounds64 a
  have exactQuotient : a.toInt * 1749024623285053783 / 2 ^ 77 = a.toInt / 86400 :=
    ediv_eq_of_scaled_error (by decide) (by decide) (by omega) (by omega)
  rw [exactQuotient, bmod64 (by omega) (by omega)]

private theorem complement (x : BitVec 64) : (~~~x).toInt = -1 - x.toInt := by
  have := x.isLt
  rw [BitVec.toInt_eq_msb_cond (~~~x), BitVec.toInt_eq_msb_cond x, BitVec.msb_not, BitVec.toNat_not]
  cases x.msb <;> simp <;> omega

private theorem xor_eq (x : BitVec 64) : (quotient .xor x).toInt = x.toInt / 86400 := by
  unfold quotient
  by_cases h : x.toInt < 0
  · have sign : x.sshiftRight 63 = BitVec.allOnes 64 := by
      apply BitVec.toInt_inj.mp
      rw [mask, ite_eq_left h, BitVec.toInt_allOnes]
      rfl
    have nonneg : 0 ≤ (~~~x).toInt := by rw [complement]; omega
    simp only [sign, BitVec.xor_allOnes]
    rw [complement, xorProduct _ nonneg, complement, reflectedDiv]
    omega
  · have sign : x.sshiftRight 63 = 0#64 := by
      apply BitVec.toInt_inj.mp
      rw [mask, ite_eq_right h, BitVec.toInt_zero]
    simp only [sign, BitVec.xor_zero, xorProduct x (by omega)]

-- Both high-word forms reduce to this biased reciprocal.
private theorem robisonFloor (x : BitVec 64) :
    (13992196986280430263 * x.toInt + 6996060546143354880) / 1208925819614629174706176 =
      x.toInt / 86400 := by
  have hx := bounds64 x
  exact ediv_eq_of_scaled_error (by decide) (by decide) (by omega) (by omega)

private theorem robisonV1_eq (x : BitVec 64) :
    (quotient .robisonV1 x).toInt = x.toInt / 86400 := by
  have hx := bounds64 x
  simp only [quotient, asr, narrow64, BitVec.toInt_add, wideMul,
    BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 128)]
  let w := x.toInt * -4454547087429121353 + 6996060546143354880
  change (((w.bmod (2 ^ 128) / 2 ^ 64).bmod (2 ^ 64) + x.toInt).bmod (2 ^ 64)) / 2 ^ 16 = _
  rw [bmod128 (x := w) (by dsimp [w]; omega) (by dsimp [w]; omega),
    bmod64 (x := w / 2 ^ 64) (by dsimp [w]; omega) (by dsimp [w]; omega),
    bmod64 (by dsimp [w]; omega) (by dsimp [w]; omega), ← robisonFloor x]
  dsimp [w]
  omega

-- The low word represents a nonnegative residue even for a negative product.
private theorem loWord (w : BitVec 128) :
    ((w.setWidth 64).toNat : Int) = w.toInt % 2 ^ 64 := by
  rw [BitVec.toNat_setWidth, Int.natCast_emod, ← BitVec.toInt_emod_two_pow w]
  exact Int.emod_emod_of_dvd _ (by decide)

private theorem carry (w : BitVec 128) :
    ((w.setWidth 64 + ((0x6117 : BitVec 64) <<< (48 : Nat))).ult (w.setWidth 64) : Prop) ↔
      18446744073709551616 ≤ w.toInt % 18446744073709551616 + 6996060546143354880 := by
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_add]
  have lo := loWord w
  have bound := (w.setWidth 64).isLt
  change ((w.setWidth 64).toNat + 6996060546143354880) % 18446744073709551616 <
    (w.setWidth 64).toNat ↔ _
  omega

private theorem robisonV2_eq (x : BitVec 64) :
    (quotient .robisonV2 x).toInt = x.toInt / 86400 := by
  have hx := bounds64 x
  simp only [quotient, asr, BitVec.toInt_add, narrow64, bitToInt]
  simp only [carry, wideMul, show (-4454547087429121353 : BitVec 64).toInt =
    (-4454547087429121353 : Int) by decide]
  generalize hp : x.toInt * -4454547087429121353 = p
  generalize hc : (if (18446744073709551616 : Int) ≤ p % 18446744073709551616 + 6996060546143354880
      then (1 : Int) else 0) = c
  have carryBounds : 0 ≤ c ∧ c ≤ 1 := by rw [← hc]; split <;> omega
  rw [bmod64 (x := p / 2 ^ 64) (by omega) (by omega),
    bmod64 (x := p / 2 ^ 64 + x.toInt) (by omega) (by omega),
    bmod64 (by omega) (by omega), ← robisonFloor x]
  have carryAddsBias : (p + 6996060546143354880) / 18446744073709551616 =
      p / 18446744073709551616 + c := by
    rw [Int.add_ediv_of_pos (by decide),
      show (6996060546143354880 : Int) / 18446744073709551616 = 0 by decide,
      show (6996060546143354880 : Int) % 18446744073709551616 = 6996060546143354880 by decide,
      Int.add_zero, hc]
  change (p / 18446744073709551616 + x.toInt + c) / 2 ^ 16 = _
  rw [Int.add_right_comm, ← carryAddsBias, ← Int.add_mul_ediv_left _ _ (by decide),
    Int.ediv_ediv_of_nonneg (by decide)]
  congr 1
  omega

theorem quotient_eq (profile : Profile) (x : BitVec 64) :
    (quotient profile x).toInt = Int.ediv x.toInt 86400 := by
  cases profile
  · exact remainderCorrection_eq x
  · exact productCorrection_eq x
  · exact signedDivisorCorrection_eq x
  · exact granlundMontgomery_eq x
  · exact xor_eq x
  · exact robisonV1_eq x
  · exact robisonV2_eq x
  · exact signSelected_eq x

theorem dayRemainder_eq (profile : Profile) (x : BitVec 64) :
    (dayRemainder profile x).toInt = Int.emod x.toInt 86400 := by
  have hx := bounds64 x
  have prod : ((quotient profile x).signExtend 128 * 86400).toInt =
      (x.toInt / 86400) * 86400 := by
    change ((quotient profile x).signExtend 128 * (86400 : BitVec 64).signExtend 128).toInt = _
    rw [wideMul, quotient_eq]
    rfl
  rw [dayRemainder, narrow64, BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by decide),
    prod, bmod128 (x := x.toInt - (x.toInt / 86400) * 86400) (by omega) (by omega)]
  change (x.toInt - (x.toInt / 86400) * 86400).bmod (2 ^ 64) = x.toInt % 86400
  rw [bmod64 (by omega) (by omega)]
  omega

theorem narrowProduct_iff (profile : Profile) (x : BitVec 64) :
    (-9223372036854775808 ≤ (quotient profile x).toInt * 86400 ∧
      (quotient profile x).toInt * 86400 < 9223372036854775808) ↔
    -9223372036854720000 ≤ x.toInt := by
  have hx := bounds64 x
  rw [quotient_eq]
  change (-9223372036854775808 ≤ (x.toInt / 86400) * 86400 ∧
    (x.toInt / 86400) * 86400 < 9223372036854775808) ↔ -9223372036854720000 ≤ x.toInt
  omega

end Silmaril.Proofs.Numeric.JoffeFloorDivision
