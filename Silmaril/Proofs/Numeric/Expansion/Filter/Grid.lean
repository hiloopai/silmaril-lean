module

public import Silmaril.Numeric.Expansion.Filter.Defs
import Silmaril.Numeric.Ieee754.Precision.Thms
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Numeric.Expansion.Filter

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion.Filter

variable {F : Std.Interchange}

theorem finite_iff (x : Binary F) :
    Finite x ↔ ∃ s m, x.datum = .fin s m := by
  unfold Silmaril.Numeric.Expansion.Filter.Finite Binary.datum Std.Interchange.decode
  split_ifs <;> simp_all

private theorem decoded (x : Binary F) (hx : Finite x) :
    value x = Std.signed x.fields.sign ((significand x : ℚ) * step F (shift x)) := by
  unfold value Binary.datum Std.Interchange.decode
  rw [ite_eq_right hx]
  by_cases h : x.fields.exp = 0
  · simp [h, significand, shift, step]
  · have he : ((x.fields.exp - 1 : ℕ) : ℤ) = (x.fields.exp : ℤ) - 1 := by omega
    simp [h, significand, shift, step, he]

private theorem step_add (d k : ℕ) :
    step F (d + k) = step F d * (2 : ℚ) ^ k := by
  unfold step
  rw [Nat.cast_add, add_right_comm, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]

theorem value_index (x : Binary F) (hx : Finite x) :
    value x = (index x : ℚ) * step F 0 := by
  have h := step_add (F := F) 0 (shift x)
  rw [zero_add] at h
  rw [decoded x hx, h]
  simp only [index, Nat.shiftLeft_eq, withSign, Std.signed]
  split <;> push_cast <;> ring

private theorem significand_lt (x : Binary F) : significand x < 2 ^ (F.t + 1) := by
  have hf : x.fields.frac < 2 ^ F.t := Nat.mod_lt _ (by positivity)
  rw [significand, pow_succ]
  split <;> omega

theorem index_bound (x : Binary F) (hx : Finite x) :
    |index x| < 2 ^ indexBits F := by
  have he : x.fields.exp < 2 ^ F.w := Nat.mod_lt _ (by positivity)
  have hs : shift x ≤ F.expMax - 2 := by
    change x.fields.exp ≠ 2 ^ F.w - 1 at hx
    unfold shift Std.Interchange.expMax
    omega
  have hm : significand x * 2 ^ shift x < 2 ^ indexBits F := by
    rw [indexBits, pow_add]
    exact (Nat.mul_lt_mul_of_pos_right (significand_lt x) (by positivity)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs))
  have hm' : (↑(significand x * 2 ^ shift x) : ℤ) < 2 ^ indexBits F := by exact_mod_cast hm
  unfold index withSign
  rw [Nat.shiftLeft_eq]
  split <;> simpa only [abs_neg, Int.abs_natCast] using hm'

private theorem roundMag_error (m k : ℕ) :
    |(roundMag m k : ℚ) - (m : ℚ) / 2 ^ k| ≤ 1 / 2 := by
  let n := (2 * m) / 2 ^ k
  have hlo : n * 2 ^ k ≤ 2 * m := Nat.div_mul_le_self _ _
  have hhi : 2 * m < (n + 1) * 2 ^ k :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self n)
  have hp : (0 : ℚ) < 2 ^ k := by positivity
  have lo : (n : ℚ) ≤ (2 * m : ℚ) / 2 ^ k :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast hlo)
  have hi : (2 * m : ℚ) / 2 ^ k < (n : ℚ) + 1 :=
    (div_lt_iff₀ hp).mpr (by exact_mod_cast hhi)
  have hr : roundMag m k = (n + 1) / 2 := by rw [roundMag, Nat.shiftRight_eq_div_pow]
  have l : n ≤ 2 * roundMag m k := by omega
  have u : 2 * roundMag m k ≤ n + 1 := by omega
  have l' : (n : ℚ) ≤ 2 * roundMag m k := by exact_mod_cast l
  have u' : (2 : ℚ) * roundMag m k ≤ n + 1 := by exact_mod_cast u
  rw [mul_div_assoc] at lo hi
  rw [abs_le]
  constructor <;> linarith only [lo, hi, l', u']

theorem rounded_error (x : Binary F) (hx : Finite x) {d : ℕ} (hd : shift x ≤ d) :
    |(rounded x d : ℚ) - value x / step F d| ≤ 1 / 2 := by
  have hs := step_add (F := F) (shift x) (d - shift x)
  rw [Nat.add_sub_of_le hd] at hs
  have hz : step F (shift x) ≠ 0 := by unfold step; positivity
  have hv : value x / step F d =
      Std.signed x.fields.sign ((significand x : ℚ) / 2 ^ (d - shift x)) := by
    rw [decoded x hx, hs, mul_comm (significand x : ℚ)]
    unfold Std.signed
    split <;> simp [neg_div, mul_div_mul_left _ _ hz]
  have hr : (rounded x d : ℚ) =
      Std.signed x.fields.sign (roundMag (significand x) (d - shift x)) := by
    unfold rounded withSign Std.signed
    split <;> simp
  rw [hr, hv]
  refine le_of_eq_of_le (Precision.signed_error _ _ _) ?_
  exact roundMag_error _ _

theorem rounded_bound (x : Binary F) {d : ℕ} (hd : shift x + (F.t + 1 - 29) ≤ d) :
    |rounded x d| ≤ 2 ^ 29 := by
  have hm := significand_lt x
  have he : F.t + 1 ≤ 29 + (d - shift x) := by omega
  have hb := hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  rw [pow_add] at hb
  have hu : (2 * significand x) / 2 ^ (d - shift x) < 2 ^ 30 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    omega
  have h : roundMag (significand x) (d - shift x) ≤ 2 ^ 29 := by
    rw [roundMag, Nat.shiftRight_eq_div_pow]
    omega
  have h' : (roundMag (significand x) (d - shift x) : ℤ) ≤ 2 ^ 29 := by exact_mod_cast h
  unfold rounded withSign
  split <;> simpa using h'

end Silmaril.Proofs.Numeric.Expansion.Filter
