module

import Silmaril.Science.Geodesy.Projections.Thms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Silmaril.Science.Geodesy.Projections.Tests

private theorem equator : MercatorLatitude 0 := by
  change -(Real.pi / 2) < 0 ∧ 0 < Real.pi / 2
  exact ⟨neg_lt_zero.mpr (half_pos Real.pi_pos), half_pos Real.pi_pos⟩

example : mercator? 2 (Real.pi, 0) = some (2 * Real.pi, 0) := by
  rw [mercator?, ite_eq_left ⟨by norm_num, equator⟩]
  simp [mercator, mercatorNorthing, Real.tan_pi_div_four]

example : mercator? 2 (longitudeOffset 0 Real.pi, 0) = some (-(2 * Real.pi), 0) := by
  have hSeam : longitudeOffset 0 Real.pi = -Real.pi := by
    simpa using longitudeOffset_antimeridian 0
  rw [hSeam, mercator?, ite_eq_left ⟨by norm_num, equator⟩]
  simp [mercator, mercatorNorthing, Real.tan_pi_div_four]

example : mercator? 2 (0, Real.pi / 2) = none ∧
    mercator? 2 (0, -(Real.pi / 2)) = none := by
  simp [mercator?, MercatorLatitude]

example : lambert? 0 (0, 0) = none := by simp [lambert?]

example : lambert? 2 (0, Real.pi) = none := by
  have h : ¬ Real.pi ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  simp [lambert?, LambertLatitude, h]

example : lambert? 3 (1, Real.pi / 6) = some (3, 3 / 2) := by
  have h : LambertLatitude (Real.pi / 6) := by
    change -(Real.pi / 2) ≤ Real.pi / 6 ∧ Real.pi / 6 ≤ Real.pi / 2
    constructor <;> linarith [Real.pi_pos]
  rw [lambert?, ite_eq_left ⟨by norm_num, h⟩]
  norm_num [lambert, Real.sin_pi_div_six]

example : lambert? 3 (1, Real.pi / 2) = some (3, 3) ∧
    lambert? 3 (1, -(Real.pi / 2)) = some (3, -3) := by
  have h : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  simp [lambert?, LambertLatitude, lambert, h, Real.sin_pi_div_two, Real.sin_neg]

example : HasDerivAt (mercatorNorthing 3) 6 (Real.pi / 3) := by
  have h : MercatorLatitude (Real.pi / 3) := by
    change -(Real.pi / 2) < Real.pi / 3 ∧ Real.pi / 3 < Real.pi / 2
    constructor <;> linarith [Real.pi_pos]
  have hScale : mercatorScale (Real.pi / 3) = 2 := by
    norm_num [mercatorScale, Real.cos_pi_div_three]
  convert hasDerivAt_mercatorNorthing 3 h using 1
  norm_num [hScale]

example {φ₁ φ₂ : ℝ} (h₁ : |φ₁| ≤ Real.pi / 3) (h₂ : |φ₂| ≤ Real.pi / 3) :
    |mercatorNorthing 3 φ₂ - mercatorNorthing 3 φ₁| ≤ 2 * (3 * |φ₂ - φ₁|) := by
  have hScale : mercatorScale (Real.pi / 3) = 2 := by
    norm_num [mercatorScale, Real.cos_pi_div_three]
  simpa only [hScale] using
    mercator_meridional_dist_le (by norm_num : (0 : ℝ) < 3) (by linarith [Real.pi_pos]) h₁ h₂

example : coordinateJacobian (fderiv ℝ (lambert 3) (1, Real.pi / 3)) = 9 / 2 := by
  rw [lambert_jacobian]
  norm_num [sphereAreaDensity, Real.cos_pi_div_three]

end Silmaril.Science.Geodesy.Projections.Tests
