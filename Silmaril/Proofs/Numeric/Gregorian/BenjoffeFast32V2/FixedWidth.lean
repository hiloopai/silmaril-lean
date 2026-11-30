module

public import Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Defs
import Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2.Phase

/-! C++20 signed operations and unsigned arithmetic in the decoder. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2

open Silmaril.Numeric.Gregorian.BenjoffeFast32V2
open Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Internal

private theorem cmp_small (width : CompareWidth) {value : Int}
    (lo : 0 ≤ value) (hi : value < 4294967296) : value % width.modulus = value := by
  apply Int.emod_eq_of_lt lo
  cases width <;> dsimp [CompareWidth.modulus] <;> omega

private theorem cmp_low32 (width : CompareWidth) (value : Int) :
    u32 (value % width.modulus) = u32 value := by
  unfold u32
  apply Int.emod_emod_of_dvd
  cases width
  · exact ⟨1, by decide⟩
  · exact ⟨4294967296, by decide⟩

private theorem cast_year (width : CompareWidth) (bias year bump : Int)
    (lo : -2147483648 ≤ bias + year + bump) (hi : bias + year + bump < 2147483648) :
    (BitVec.ofInt 32 ((u32 (bias + u32 year) + bump) % width.modulus)).toInt =
      bias + year + bump := by
  have residue : u32 ((u32 (bias + u32 year) + bump) % width.modulus) =
      u32 (bias + year + bump) := by
    rw [cmp_low32]
    simp [u32]
  have word (x : Int) : BitVec.ofInt 32 x = BitVec.ofInt 32 (u32 x) := by
    apply BitVec.eq_of_toNat_eq
    simp [u32, BitVec.toNat_ofInt]
  rw [word ((u32 (bias + u32 year) + bump) % width.modulus), residue, ← word]
  exact BitVec.toInt_ofInt_eq_self (by decide) lo hi

private theorem packed_bounds (p : Profile) (year part : Int)
    (lo : 0 ≤ part) (hi : part < p.yearPartMul) :
    0 ≤ packed p year part ∧ packed p year part < 2000000 := by
  by_cases h : 10 * p.monthSize < part
  · have hb : bump p part = true := decide_eq_true h
    simp only [packed, hb, Profile.shift, ite_true]
    cases p <;> dsimp [Profile.yearCycle, Profile.monthSize, Profile.scale, Profile.yearPartMul]
      at h hi ⊢ <;> omega
  · have hb : bump p part = false := decide_eq_false h
    simp only [packed, hb, Profile.shift, Bool.false_eq_true, ite_false]
    cases p <;> dsimp [Profile.yearCycle, Profile.monthSize, Profile.scale, Profile.yearPartMul]
      at h hi ⊢ <;> omega

private theorem rem_product_bounds (p : Profile) (packed : Int) :
    0 ≤ packed % p.monthSize * p.dayMul ∧ packed % p.monthSize * p.dayMul < 140000000000 := by
  cases p <;> dsimp [Profile.dayMul, Profile.monthSize, Profile.scale] <;> omega

set_option maxRecDepth 4096 in
/-- The C++20 word model refines the floor-division and residue model throughout
the admitted interval, for either comparison width. -/
theorem decodeCpp_refines (p : Profile) (width : CompareWidth) {day : Int}
    (h : p.DayRange day) : decodeCpp p width day = decode p day := by
  let rev := p.dayShift - day
  let c := rev * centuryMul / 140737488355328
  let j := julian rev
  let num := yearProduct j
  let y := num / 4294967296
  let part := yearPart p num
  let b := bump p part
  let k := packed p y part
  obtain ⟨revLo, revHi⟩ := reverse_bounds p h
  change 0 < rev at revLo
  change rev ≤ 1163050697 at revHi
  have dayWord : u32 (p.dayShift - u32 day) = rev := by
    unfold u32
    rw [Int.sub_emod_emod]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have revWord : rev % width.modulus = rev := cmp_small width (by omega) (by omega)
  have cenProd : u64 (rev * centuryMul) = rev * centuryMul := by
    unfold u64 centuryMul
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have cBounds : 0 ≤ c ∧ c ≤ 40000 := by dsimp [c, centuryMul]; omega
  have cWord : c % width.modulus = c := cmp_small width cBounds.1 (by omega)
  have jDef : j = rev - c / 4 + c := rfl
  have jBounds : 0 ≤ j ∧ j ≤ 1163100000 := by omega
  have subWord : (rev - c / 4) % width.modulus = rev - c / 4 := by
    have cFits : c ≤ rev := by dsimp [c, centuryMul]; omega
    exact cmp_small width (by omega) (by omega)
  have julWord : u32 (((rev - c / 4) % width.modulus + c) % width.modulus) = j := by
    rw [subWord, ← jDef, cmp_small width jBounds.1 (by omega)]
    exact Int.emod_eq_of_lt jBounds.1 (by omega)
  have mulFits : -9223372036854775808 ≤ j * yearMul ∧ j * yearMul < 9223372036854775808 := by
    dsimp [yearMul]
    omega
  let word := (BitVec.ofInt 64 j * BitVec.ofInt 64 yearMul).sshiftRight 5
  have signedNum : word.toInt = num := by
    dsimp only [word]
    rw [BitVec.toInt_sshiftRight, ← BitVec.ofInt_mul,
      BitVec.toInt_ofInt_eq_self (by decide) mulFits.1 mulFits.2, Int.shiftRight_eq_div_pow]
    rfl
  have signedYear : (word.sshiftRight 32).toInt = y := by
    rw [BitVec.toInt_sshiftRight, signedNum, Int.shiftRight_eq_div_pow]
    rfl
  have low := Int.emod_nonneg num (by decide : (4294967296 : Int) ≠ 0)
  have lowHi := Int.emod_lt_of_pos num (by decide : (4294967296 : Int) > 0)
  have partProd : u64 (u32 num * p.yearPartMul) = u32 num * p.yearPartMul := by
    unfold u64 u32
    cases p <;> dsimp [Profile.yearPartMul] <;>
      exact Int.emod_eq_of_lt (by omega) (by omega)
  have partBounds : 0 ≤ part ∧ part < p.yearPartMul := by
    dsimp only [part, yearPart, u32]
    cases p <;> dsimp [Profile.yearPartMul] <;> omega
  have partWord : part % width.modulus = part := by
    apply cmp_small width partBounds.1
    have hi := partBounds.2
    cases p <;> dsimp [Profile.yearPartMul] at hi <;> omega
  have cutoffWord : u32 (10 * p.monthSize) = 10 * p.monthSize := by cases p <;> decide
  have compareWord (v : Int) : decide (u32 (10 * p.monthSize) < v) = bump p v := by
    rw [bump, cutoffWord]
  have maskWord : (((u32 y).toNat &&& 3 : Nat) : Int) = y % 4 := by
    have mask (n : Nat) : n &&& 3 = n % 4 := Nat.and_two_pow_sub_one_eq_mod n 2
    have nonneg : 0 ≤ u32 y := Int.emod_nonneg y (by decide : (4294967296 : Int) ≠ 0)
    rw [mask, ← Int.ofNat_mod_ofNat, Int.toNat_of_nonneg nonneg]
    exact Int.emod_emod_of_dvd y ⟨1073741824, by decide⟩
  have cycleWord : u32 (y % 4 * p.yearCycle) = y % 4 * p.yearCycle := by
    unfold u32
    cases p <;> dsimp [Profile.yearCycle, Profile.monthSize, Profile.scale] <;>
      exact Int.emod_eq_of_lt (by omega) (by omega)
  obtain ⟨kLo, kHi⟩ := packed_bounds p y part partBounds.1 partBounds.2
  have packedWord :
      (((y % 4 * p.yearCycle + p.shift (bump p part) % width.modulus) % width.modulus) + part) %
        width.modulus = k := by
    rw [Int.add_emod_emod, Int.emod_add_emod]
    exact cmp_small width kLo (show k < 4294967296 by omega)
  have monthWord : u32 (k / p.monthSize) = k / p.monthSize := by
    unfold u32
    cases p <;> dsimp [Profile.monthSize, Profile.scale] <;>
      exact Int.emod_eq_of_lt (by omega) (by omega)
  obtain ⟨dayProdLo, dayProdHi⟩ := rem_product_bounds p k
  have dayProd : u64 (k % p.monthSize * p.dayMul) = k % p.monthSize * p.dayMul :=
    Int.emod_eq_of_lt dayProdLo (by omega)
  have dayWord' : u32 (u32 (k % p.monthSize * p.dayMul / 4294967296) + 1) =
      k % p.monthSize * p.dayMul / 4294967296 + 1 := by
    unfold u32
    rw [Int.emod_add_emod]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have yearBounds : -2147483648 ≤ p.yearShift + y + (if b then 1 else 0) ∧
      p.yearShift + y + (if b then 1 else 0) < 2147483648 := by
    have yBounds : -4000000 ≤ y ∧ y ≤ 0 := by dsimp [y, num, yearProduct, yearMul]; omega
    cases p <;> dsimp [Profile.yearShift, Profile.eras] <;> split <;> omega
  unfold decodeCpp decode
  dsimp only
  simp only [dayWord, revWord, cenProd, show rev * centuryMul / 140737488355328 = c from rfl,
    cWord, julWord, show (BitVec.ofInt 64 j * BitVec.ofInt 64 yearMul).sshiftRight 5 = word from rfl,
    signedNum, signedYear, partProd, show u32 num * p.yearPartMul / 4294967296 = part from rfl,
    partWord, compareWord, maskWord, cycleWord, packedWord, monthWord, dayProd, dayWord']
  rw [cast_year width p.yearShift y (if b then 1 else 0) yearBounds.1 yearBounds.2]

end Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2
