module

public import Silmaril.Numeric.Gregorian.JoffeJanuary.Defs
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary.Leap
import Init.Data.SInt.Lemmas

public section

namespace Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.JoffeJanuary

private theorem divAnd (p m s k : Nat) (mask : m / 2 ^ s = 2 ^ k - 1) :
    (p &&& m) / 2 ^ s = (p / 2 ^ s) % 2 ^ k := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, mask, Nat.and_two_pow_sub_one_eq_mod]

private theorem modAnd (p m s k : Nat) (mask : m % 2 ^ s = 2 ^ k - 1)
    (width : k ≤ s) : (p &&& m) % 2 ^ s = p % 2 ^ k := by
  rw [Nat.and_mod_two_pow, mask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd]
  exact Nat.pow_dvd_pow 2 width

private theorem mask32 (p : BitVec 32) :
    (p &&& 3221352463) ≤ 126976 ↔
      p.toNat / 1073741824 = 0 ∧ (p.toNat / 4096 % 32 ≠ 31 ∨ p.toNat % 16 = 0) := by
  change p.toNat &&& 3221352463 ≤ 126976 ↔ _
  let v := p.toNat &&& 3221352463
  change v ≤ 126976 ↔ _
  have hi : v / 1073741824 = p.toNat / 1073741824 % 4 := divAnd _ _ 30 2 (by decide)
  have rest : v % 1073741824 = (p.toNat % 1073741824) &&& 126991 :=
    Nat.and_mod_two_pow (n := 30)
  have mid : v % 1073741824 / 4096 = p.toNat % 1073741824 / 4096 % 32 := by
    rw [rest]; exact divAnd _ _ 12 5 (by decide)
  have low : v % 4096 = p.toNat % 16 := modAnd _ _ 12 4 (by decide) (by decide)
  have bound := p.isLt
  change p.toNat < 4294967296 at bound
  have midValue : p.toNat % 1073741824 / 4096 % 32 = p.toNat / 4096 % 32 := by
    have splitDiv : p.toNat / 4096 / 262144 = p.toNat / 1073741824 := Nat.div_div_eq_div_mul _ _ _
    omega
  rw [midValue] at mid
  omega

private theorem mask64 (p : BitVec 64) :
    (p &&& 13835058121854156815) ≤ 66571993088 ↔
      p.toNat / 4611686018427387904 = 0 ∧
        (p.toNat / 2147483648 % 32 ≠ 31 ∨ p.toNat % 16 = 0) := by
  change p.toNat &&& 13835058121854156815 ≤ 66571993088 ↔ _
  let v := p.toNat &&& 13835058121854156815
  change v ≤ 66571993088 ↔ _
  have hi : v / 4611686018427387904 = p.toNat / 4611686018427387904 % 4 :=
    divAnd _ _ 62 2 (by decide)
  have rest : v % 4611686018427387904 = (p.toNat % 4611686018427387904) &&& 66571993103 :=
    Nat.and_mod_two_pow (n := 62)
  have mid : v % 4611686018427387904 / 2147483648 =
      p.toNat % 4611686018427387904 / 2147483648 % 32 := by
    rw [rest]; exact divAnd _ _ 31 5 (by decide)
  have low : v % 2147483648 = p.toNat % 16 := modAnd _ _ 31 4 (by decide) (by decide)
  have bound := p.isLt
  change p.toNat < 18446744073709551616 at bound
  have midValue : p.toNat % 4611686018427387904 / 2147483648 % 32 =
      p.toNat / 2147483648 % 32 := by
    have splitDiv : p.toNat / 2147483648 / 2147483648 = p.toNat / 4611686018427387904 :=
      Nat.div_div_eq_div_mul _ _ _
    omega
  rw [midValue] at mid
  omega

-- Check the affine middle-field numerator at both ends of each residue class.
private def middleEndpoints (lo hi a period drift r : Int) : Prop :=
  let first := a * r - drift * ((hi - r) / 100)
  let last := a * r - drift * ((lo - r + 99) / 100)
  let base := period * (first / period)
  base ≤ first ∧ last < base + period ∧
    if r = 0 then base + period * 31 / 32 ≤ first else last < base + period * 31 / 32

private instance (lo hi a period drift r : Int) :
    Decidable (middleEndpoints lo hi a period drift r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ if r = 0 then _ else _))

private theorem middle {y hi a period drift : Int}
    (range : 1 ≤ y ∧ y ≤ hi) (four : y % 4 = 0) (driftNonneg : 0 ≤ drift)
    (cycle : ∃ k : Int, a * 100 = period * k - drift)
    (cert : ∀ r : Fin 25, middleEndpoints 1 hi a period drift (4 * (r.val : Int))) :
    (period * 31 / 32 ≤ (a * y) % period ↔ y % 100 = 0) := by
  obtain ⟨k, hk⟩ := cycle
  let q := y / 100
  let r := y % 100
  have decompose : y = r + 100 * q := (Int.emod_add_mul_ediv y 100).symm
  let i : Fin 25 := ⟨(r / 4).toNat, by dsimp [r]; omega⟩
  have phase : 4 * (i.val : Int) = r := by simp only [i, r]; omega
  have checked := cert i
  rw [phase] at checked
  let first := a * r - drift * ((hi - r) / 100)
  let last := a * r - drift * ((1 - r + 99) / 100)
  let base := period * (first / period)
  change base ≤ first ∧ last < base + period ∧
    (if r = 0 then base + period * 31 / 32 ≤ first else last < base + period * 31 / 32) at checked
  let value := a * r - drift * q
  have bounds : first ≤ value ∧ value ≤ last := by
    have hq : (1 - r + 99) / 100 ≤ q ∧ q ≤ (hi - r) / 100 := by omega
    exact ⟨Int.sub_le_sub_left (Int.mul_le_mul_of_nonneg_left hq.2 driftNonneg) _,
      Int.sub_le_sub_left (Int.mul_le_mul_of_nonneg_left hq.1 driftNonneg) _⟩
  have low : (a * y) % period = value - base := by
    have expand : a * y = value + period * (k * q) := by
      conv => lhs; rw [decompose, Int.mul_add, ← Int.mul_assoc, hk, Int.sub_mul, Int.mul_assoc]
      dsimp only [value]
      omega
    rw [expand, Int.add_mul_emod_self_left]
    conv => lhs; lhs; rw [show value = value - base + period * (first / period) by
      dsimp only [base]; omega]
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  change period * 31 / 32 ≤ (a * y) % period ↔ r = 0
  rw [low]
  by_cases hr : r = 0
  · have bound := checked.2.2
    rw [ite_eq_left hr] at bound
    exact iff_of_true (by omega) hr
  · have bound := checked.2.2
    rw [ite_eq_right hr] at bound
    exact iff_of_false (by omega) hr

private theorem product_parts {top a y : Int} (range : 0 ≤ a * y ∧ a * y < top) :
    ((top + a) * y) % (4 * top) = top * (y % 4) + a * y := by
  have bounds : 0 ≤ y % 4 ∧ y % 4 ≤ 3 := by omega
  have topPos : 0 < top := by omega
  have upper : top * (y % 4) ≤ top * 3 :=
    Int.mul_le_mul_of_nonneg_left bounds.2 (by omega)
  have lower : 0 ≤ top * (y % 4) := Int.mul_nonneg (by omega) bounds.1
  have expand : (top + a) * y = (top * (y % 4) + a * y) + (4 * top) * (y / 4) := by
    rw [Int.add_mul, show 4 * top = top * 4 by omega, Int.mul_assoc]
    rw [Int.add_right_comm, ← Int.mul_add, Int.emod_add_mul_ediv]
  rw [expand, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

theorem huffner32_eq (year : BitVec 32) (range : year.toNat ≤ 102499) :
    huffner32 year = isLeapYear year.toNat := by
  let y : Int := year.toNat
  let p := year * (1073750999 : BitVec 32)
  have hr : 0 ≤ y ∧ y ≤ 102499 := by dsimp [y]; omega
  have vp : (p.toNat : Int) = 1073741824 * (y % 4) + 9175 * y := by
    have prod := product_parts (top := 1073741824) (a := 9175) (y := y) (by omega)
    change (1073750999 * y) % 4294967296 = _ at prod
    rw [Int.mul_comm] at prod
    have bits : year = BitVec.ofInt 32 y := by simp [y]
    have prodBits : p = BitVec.ofInt 32 (y * 1073750999) := by
      rw [BitVec.ofInt_mul, ← bits]
      rfl
    rw [prodBits, BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    exact prod
  rw [Bool.eq_iff_iff, isLeapYear_iff]
  simp only [huffner32, decide_eq_true_eq, Int.dvd_iff_emod_eq_zero]
  change (p &&& 3221352463) ≤ 126976 ↔ y % 4 = 0 ∧ (¬ y % 100 = 0 ∨ y % 400 = 0)
  rw [mask32]
  have high : p.toNat / 1073741824 = 0 ↔ y % 4 = 0 := by omega
  rw [high]
  refine and_congr_right fun four => ?_
  by_cases zero : y = 0
  · simp only [zero, Int.zero_emod, not_true_eq_false, or_true, iff_true]
    exact Or.inr (by omega)
  · have mid := middle (hi := 102499) (a := 9175) (period := 131072) (drift := 4)
      (by omega) four (by decide) ⟨7, by decide⟩ (by decide)
    have value : (p.toNat : Int) = 9175 * y := by simpa [four] using vp
    have middleBits : p.toNat / 4096 % 32 = 31 ↔ y % 100 = 0 := by
      rw [← Int.ofNat_inj]
      change ((p.toNat : Int) / 4096 % 32 = 31 ↔ _)
      rw [value, ← mid]
      have threshold (v : Int) : v / 4096 % 32 = 31 ↔ 126976 ≤ v % 131072 := by
        have div : v / 4096 / 32 = v / 131072 := Int.ediv_ediv_of_nonneg (by decide)
        omega
      exact threshold _
    have low : p.toNat % 16 = 0 ↔ y % 16 = 0 := by
      rw [← Int.ofNat_inj]
      change (p.toNat : Int) % 16 = 0 ↔ _
      rw [value, Int.mul_emod, show (9175 : Int) % 16 = 7 by decide]
      omega
    rw [ne_eq, middleBits, low]
    omega

set_option maxRecDepth 2048 in
private theorem huffner64_top :
    ∀ i : Fin 100, huffner64 (BitVec.ofNat 64 (5965232400 + i.val)) =
      Silmaril.Numeric.Gregorian.JoffeJanuary.centuryLeap (5965232400 + (i.val : Int)) := by decide

theorem huffner64_eq (year : BitVec 64) (range : year.toNat ≤ 5965232499) :
    huffner64 year = isLeapYear year.toNat := by
  let y : Int := year.toNat
  by_cases top : 5965232400 ≤ year.toNat
  · let i : Fin 100 := ⟨year.toNat - 5965232400, by omega⟩
    have val : 5965232400 + i.val = year.toNat := by dsimp [i]; omega
    have eq := huffner64_top i
    change huffner64 (BitVec.ofNat 64 (5965232400 + i.val)) =
      Silmaril.Numeric.Gregorian.JoffeJanuary.centuryLeap ((5965232400 + i.val : Nat) : Int) at eq
    rw [centuryLeap_eq, val, BitVec.ofNat_toNat] at eq
    exact eq
  let p := year * (4611686019114582671 : BitVec 64)
  have hr : 0 ≤ y ∧ y ≤ 5965232399 := by dsimp [y]; omega
  have vp : (p.toNat : Int) = 4611686018427387904 * (y % 4) + 687194767 * y := by
    have prod := product_parts (top := 4611686018427387904) (a := 687194767) (y := y) (by omega)
    change (4611686019114582671 * y) % 18446744073709551616 = _ at prod
    rw [Int.mul_comm] at prod
    have bits : year = BitVec.ofInt 64 y := by simp [y]
    have prodBits : p = BitVec.ofInt 64 (y * 4611686019114582671) := by
      rw [BitVec.ofInt_mul, ← bits]
      rfl
    rw [prodBits, BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    exact prod
  rw [Bool.eq_iff_iff, isLeapYear_iff]
  simp only [huffner64, decide_eq_true_eq, Int.dvd_iff_emod_eq_zero]
  change (p &&& 13835058121854156815) ≤ 66571993088 ↔
    y % 4 = 0 ∧ (¬ y % 100 = 0 ∨ y % 400 = 0)
  rw [mask64]
  have high : p.toNat / 4611686018427387904 = 0 ↔ y % 4 = 0 := by omega
  rw [high]
  refine and_congr_right fun four => ?_
  by_cases zero : y = 0
  · simp only [zero, Int.zero_emod, not_true_eq_false, or_true, iff_true]
    exact Or.inr (by omega)
  · have mid := middle (hi := 5965232399) (a := 687194767) (period := 68719476736) (drift := 36)
      (by omega) four (by decide) ⟨1, by decide⟩ (by decide)
    have value : (p.toNat : Int) = 687194767 * y := by simpa [four] using vp
    have middleBits : p.toNat / 2147483648 % 32 = 31 ↔ y % 100 = 0 := by
      rw [← Int.ofNat_inj]
      change ((p.toNat : Int) / 2147483648 % 32 = 31 ↔ _)
      rw [value, ← mid]
      have threshold (v : Int) : v / 2147483648 % 32 = 31 ↔ 66571993088 ≤ v % 68719476736 := by
        have div : v / 2147483648 / 32 = v / 68719476736 := Int.ediv_ediv_of_nonneg (by decide)
        omega
      exact threshold _
    have low : p.toNat % 16 = 0 ↔ y % 16 = 0 := by
      rw [← Int.ofNat_inj]
      change (p.toNat : Int) % 16 = 0 ↔ _
      rw [value, Int.mul_emod, show (687194767 : Int) % 16 = 15 by decide]
      omega
    rw [ne_eq, middleBits, low]
    omega

theorem huffner16_eq (year : Int16) : huffner16 year = isLeapYear year.toInt := by
  have lo := year.le_toInt
  have hi := year.toInt_lt
  change -32768 ≤ year.toInt at lo
  change year.toInt < 32768 at hi
  have bits : (BitVec.ofInt 32 (year.toInt + 32800)).toNat = (year.toInt + 32800).toNat := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
  have bounds : (BitVec.ofInt 32 (year.toInt + 32800)).toNat ≤ 102499 := by rw [bits]; omega
  rw [huffner16, huffner32_eq _ bounds, bits, Int.toNat_of_nonneg (by omega)]
  rw [Bool.eq_iff_iff]
  simp only [isLeapYear_iff, Int.dvd_iff_emod_eq_zero]
  omega

theorem huffnerAbs32_eq (year : Int32) : huffnerAbs32 year = isLeapYear year.toInt := by
  have lo := year.le_toInt
  have hi := year.toInt_lt
  change -2147483648 ≤ year.toInt at lo
  change year.toInt < 2147483648 at hi
  have bits : (BitVec.ofNat 64 year.toInt.natAbs).toNat = year.toInt.natAbs := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have bounds : (BitVec.ofNat 64 year.toInt.natAbs).toNat ≤ 5965232499 := by rw [bits]; omega
  rw [huffnerAbs32, huffner64_eq _ bounds, bits, Bool.eq_iff_iff]
  simp only [isLeapYear_iff]
  have absDvd (n : Nat) : (n : Int) ∣ (year.toInt.natAbs : Int) ↔ (n : Int) ∣ year.toInt := by
    simp only [Int.ofNat_dvd_left, Int.natAbs_natCast]
  exact and_congr (absDvd 4) (or_congr (not_congr (absDvd 100)) (absDvd 400))

end Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary
