module

public import Silmaril.Science.Astronomy.Solar.Defs
import Mathlib.Tactic.Linarith

public noncomputable section

namespace Silmaril.Proofs.Science.Astronomy.Solar

open Silmaril.Science.Astronomy Silmaril.Science.Astronomy.Solar

theorem eccentricity_bounds (tt : Epoch .tt) (ht : |ttCenturies tt| ≤ 2) :
    0 ≤ eccentricity tt ∧ eccentricity tt ≤ 0.017 := by
  let t := ttCenturies tt
  have ht' : -2 ≤ t ∧ t ≤ 2 := abs_le.mp ht
  have ht2 : t ^ 2 ≤ 4 :=
    by simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      (sq_le_sq₀ (abs_nonneg t) (by norm_num)).mpr ht
  change 0 ≤ 0.016708634 - t * (0.000042037 + 0.0000001267 * t) ∧
    0.016708634 - t * (0.000042037 + 0.0000001267 * t) ≤ 0.017
  constructor <;> nlinarith [ht'.1, ht'.2, sq_nonneg t]

private theorem orbitalRadius_bounds {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 0.017) (v : ℝ) :
    0.98 ≤ orbitalRadiusAU e v ∧ orbitalRadiusAU e v ≤ 1.02 := by
  have he2 : e ^ 2 ≤ (0.017 : ℝ) ^ 2 := (sq_le_sq₀ he0 (by norm_num)).mpr he1
  have hcoslo := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos v) he0
  have hcoshi := mul_le_mul_of_nonneg_left (Real.cos_le_one v) he0
  have hdlo : 0.983 ≤ 1 + e * Real.cos v := by linarith
  have hdhi : 1 + e * Real.cos v ≤ 1.017 := by linarith
  have hd : 0 < 1 + e * Real.cos v := by linarith
  unfold orbitalRadiusAU
  constructor
  · apply (le_div_iff₀ hd).2
    nlinarith
  · apply (div_le_iff₀ hd).2
    nlinarith [sq_nonneg e]

theorem lowOrderOrbit_radius_bounds (tt : Epoch .tt) (ht : |ttCenturies tt| ≤ 2) :
    0.98 ≤ (lowOrderOrbit tt).radiusAU ∧ (lowOrderOrbit tt).radiusAU ≤ 1.02 :=
  let h := eccentricity_bounds tt ht
  orbitalRadius_bounds h.1 h.2 _

end Silmaril.Proofs.Science.Astronomy.Solar
