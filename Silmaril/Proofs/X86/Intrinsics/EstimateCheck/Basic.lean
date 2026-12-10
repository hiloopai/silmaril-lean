module

public import Silmaril.X86.Intrinsics.Estimate.Thms
public import Silmaril.X86.Intrinsics.EstimateCheck.Defs

public section

namespace Silmaril.Proofs.X86.Intrinsics.EstimateCheck

open Silmaril.X86.Intrinsics.Estimate Silmaril.Numeric.Ieee754 Silmaril.Numeric.Approx

private theorem relative_of_interval {ε t z : ℝ} (ht : 0 < t)
    (lo : (1 - ε) * t < z) (hi : z < (1 + ε) * t) :
    |z - t| < ε * |t| := by
  rw [abs_of_pos ht, abs_lt]
  constructor <;> linarith

private theorem inverseRoot {ε x z : ℝ} (he : 0 ≤ ε) (hl : ε < 1)
    (hx : 0 < x) (hz : 0 ≤ z) (lo : (1 - ε)^2 < z^2 * x) (hi : z^2 * x < (1 + ε)^2) :
    |z - 1 / Real.sqrt x| < ε * |1 / Real.sqrt x| := by
  have hp := Real.sqrt_pos.mpr hx
  have eq : (z * Real.sqrt x)^2 = z^2 * x := by rw [mul_pow, Real.sq_sqrt hx.le]
  have hm := mul_nonneg hz hp.le
  apply relative_of_interval (one_div_pos.mpr hp) <;> rw [mul_one_div]
  · apply (div_lt_iff₀ hp).mpr
    exact (sq_lt_sq₀ (sub_nonneg.mpr hl.le) hm).mp (eq ▸ lo)
  · apply (lt_div_iff₀ hp).mpr
    exact (sq_lt_sq₀ hm (add_nonneg zero_le_one he)).mp (eq ▸ hi)

private theorem exponential (x : ℚ) {ε z : ℝ} (he : 0 ≤ ε) (hl : ε < 1) (hz : 0 ≤ z)
    (lo : (1 - ε)^x.den * (2 : ℝ)^x.num < z^x.den)
    (hi : z^x.den < (1 + ε)^x.den * (2 : ℝ)^x.num) :
    |z - (2 : ℝ)^(x : ℝ)| < ε * |(2 : ℝ)^(x : ℝ)| := by
  have hn := x.den_pos.ne'
  have hp : 0 < (2 : ℝ) ^ (x : ℝ) := by positivity
  have eq : ((2 : ℝ) ^ (x : ℝ)) ^ x.den = (2 : ℝ) ^ x.num := by
    rw [← Real.rpow_mul_natCast (by norm_num), Rat.cast_def,
      div_mul_cancel₀ _ (by exact_mod_cast hn), Real.rpow_intCast]
  apply relative_of_interval hp
  · apply (pow_lt_pow_iff_left₀ (mul_nonneg (sub_nonneg.mpr hl.le) hp.le) hz hn).mp
    simpa only [mul_pow, eq] using lo
  · apply (pow_lt_pow_iff_left₀ hz (mul_nonneg (add_nonneg zero_le_one he) hp.le) hn).mp
    simpa only [mul_pow, eq] using hi

private theorem strict (op : Op) (x z ε : ℚ) (he : 0 ≤ (ε : ℝ)) (hl : (ε : ℝ) < 1)
    (h : checkRat op ε x z = true) :
    |(z : ℝ) - target op x| < (ε : ℝ) * |target op x| := by
  cases op with
  | reciprocal a =>
    simp only [checkRat, decide_eq_true_eq] at h
    simp only [target]
    exact_mod_cast h.2
  | reciprocalSqrt a =>
    simp only [checkRat, decide_eq_true_eq] at h
    exact inverseRoot he hl (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)
      (by exact_mod_cast h.2.2.1) (by exact_mod_cast h.2.2.2)
  | exp2 =>
    simp only [checkRat] at h
    split at h
    · rw [decide_eq_true_eq] at h
      have eq : (2 : ℝ)^x.num = ↑((2 : ℚ)^x.num) := by push_cast; rfl
      exact exponential x he hl (by exact_mod_cast h.1)
        (by rw [eq]; exact_mod_cast h.2.1) (by rw [eq]; exact_mod_cast h.2.2)
    · contradiction

theorem check_sound {F : Std.Interchange} (op : Op) (x z : Binary F)
    (h : check op x z = true) : admissible op x z := by
  unfold check at h
  split at h
  · rename_i s a t b hx hz
    refine ⟨↑(Std.signed s a), ↑(Std.signed t b), ?_, ?_, ?_⟩
    · change toValue x.datum = _
      rw [hx]; rfl
    · change toValue z.datum = _
      rw [hz]; rfl
    · obtain ⟨he, hl⟩ := tolerance_bounds op F
      have hb := strict op _ _ _ he hl h
      unfold relative
      simp only [Real.dist_eq]
      split
      · exact hb.le
      · exact hb
  · contradiction

end Silmaril.Proofs.X86.Intrinsics.EstimateCheck
