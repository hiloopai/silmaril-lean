module

public import Silmaril.Numeric.Superaccumulator.Overlap.Defs

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Overlap

open Silmaril.Numeric.Superaccumulator.Overlap

private theorem parts (x : Finite64) : x.cut * x.scale = 2 ^ 32 := by
  unfold Finite64.cut Finite64.scale
  rw [← Nat.pow_add]
  congr 1
  omega

theorem split_bounds (x : Finite64) :
    x.index < 64 ∧ x.mantissa < 2 ^ 53 ∧
    2 ≤ x.cut ∧ x.cut ≤ 2 ^ 32 ∧ x.scale ≤ 2 ^ 31 ∧
    x.mantissa % x.cut * x.scale < 2 ^ 32 ∧ x.mantissa / x.cut < 2 ^ 52 := by
  have hi : x.index < 64 := by unfold Finite64.index Finite64.shift; omega
  have hm : x.mantissa < 2 ^ 53 := by unfold Finite64.mantissa; split <;> omega
  have hd : 2 ^ 1 ≤ x.cut := Nat.pow_le_pow_right (by decide) (by omega)
  have hu : x.cut ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : x.scale ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < x.scale := Nat.pow_pos (by decide)
  refine ⟨hi, hm, hd, hu, hs, ?_, ?_⟩
  · rw [← parts x]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by omega)) hp
  · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    omega

theorem deltas (x : Finite64) :
    within x.low (radix - 1) ∧ within x.high (2 ^ 52 - 1) := by
  have h := split_bounds x
  have hn := Nat.zero_le (x.mantissa / x.cut)
  unfold within radix Finite64.low Finite64.high signed
  split <;> omega

set_option exponentiation.threshold 2045 in
theorem term_bound (x : Finite64) : within x.units maxTerm := by
  have hm := (split_bounds x).2.1
  have he : x.shift ≤ 2045 := by unfold Finite64.shift; omega
  have h : x.mantissa * 2 ^ x.shift ≤ (2 ^ 53 - 1) * 2 ^ 2045 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) he)
  unfold within Finite64.units signed maxTerm
  split <;> omega

theorem split_exact (x : Finite64) :
    radix ^ x.index * (x.low + radix * x.high) = x.units := by
  have he : x.shift = 32 * x.index + x.shift % 32 := by
    unfold Finite64.index
    omega
  have hw : 2 ^ x.shift = (2 ^ 32) ^ x.index * x.scale := by
    rw [he, Nat.pow_add, Nat.pow_mul]
    rfl
  have hm : x.mantissa % x.cut * x.scale + 2 ^ 32 * (x.mantissa / x.cut) =
      x.mantissa * x.scale := by
    rw [← parts x, Nat.mul_right_comm x.cut, ← Nat.add_mul, Nat.mod_add_div]
  have eq : (2 ^ 32) ^ x.index *
      (x.mantissa % x.cut * x.scale + 2 ^ 32 * (x.mantissa / x.cut)) =
      x.mantissa * 2 ^ x.shift := by rw [hm, hw, Nat.mul_left_comm]
  have h := congrArg (fun n : Nat => (n : Int)) eq
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow] at h
  unfold Finite64.low Finite64.high Finite64.units signed radix
  simp only [Int.natCast_mul, Int.natCast_pow]
  split
  · rw [Int.mul_neg, ← Int.neg_add, Int.mul_neg]
    exact congrArg Neg.neg h
  · exact h

end Silmaril.Proofs.Numeric.Superaccumulator.Overlap
