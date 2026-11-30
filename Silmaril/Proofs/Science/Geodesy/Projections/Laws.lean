module

public import Silmaril.Science.Geodesy.Projections.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Science.Geodesy.Projections

open Silmaril.Science.Geodesy.Projections

private theorem seam_end : -Real.pi + 2 * Real.pi = Real.pi := by ring

theorem longitudeOffset_mem (centralMeridian longitude : ℝ) :
    longitudeOffset centralMeridian longitude ∈ Set.Ico (-Real.pi) Real.pi := by
  simpa only [longitudeOffset, seam_end] using
    toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (longitude - centralMeridian)

theorem longitudeOffset_eq_sub_of_mem {centralMeridian longitude : ℝ}
    (h : longitude - centralMeridian ∈ Set.Ico (-Real.pi) Real.pi) :
    longitudeOffset centralMeridian longitude = longitude - centralMeridian :=
  (toIcoMod_eq_self Real.two_pi_pos).2 (by rwa [seam_end])

theorem longitudeOffset_add_turns (centralMeridian longitude : ℝ) (turns : ℤ) :
    longitudeOffset centralMeridian (longitude + turns • (2 * Real.pi)) =
      longitudeOffset centralMeridian longitude := by
  unfold longitudeOffset
  rw [add_sub_right_comm, toIcoMod_add_zsmul]

theorem longitudeOffset_antimeridian (centralMeridian : ℝ) :
    longitudeOffset centralMeridian (centralMeridian + Real.pi) = -Real.pi := by
  simpa only [longitudeOffset, add_sub_cancel_left, seam_end] using
    toIcoMod_apply_right Real.two_pi_pos (-Real.pi)

theorem hasDerivAt_mercatorNorthing (radius : ℝ) {latitude : ℝ}
    (h : MercatorLatitude latitude) :
    HasDerivAt (mercatorNorthing radius) (radius * mercatorScale latitude) latitude := by
  rcases h with ⟨hLower, hUpper⟩
  let angle := Real.pi / 4 + latitude / 2
  have hAnglePos : 0 < angle := by
    dsimp [angle]
    linarith
  have hAngleUpper : angle < Real.pi / 2 := by
    dsimp [angle]
    linarith
  have hSin := Real.sin_pos_of_pos_of_lt_pi hAnglePos (by linarith [Real.pi_pos])
  have hCos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hAngleUpper⟩
  have hTan := Real.tan_pos_of_pos_of_lt_pi_div_two hAnglePos hAngleUpper
  have hAngle : HasDerivAt (fun t : ℝ => Real.pi / 4 + t / 2) (1 / 2) latitude :=
    ((hasDerivAt_id' latitude).div_const (2 : ℝ)).const_add (Real.pi / 4)
  have hLog := (Real.hasDerivAt_log hTan.ne').comp latitude
    ((Real.hasDerivAt_tan hCos.ne').comp latitude hAngle)
  have hDouble : 2 * angle = Real.pi / 2 - (-latitude) := by
    dsimp [angle]
    ring
  have hIdentity : Real.cos latitude = 2 * Real.sin angle * Real.cos angle := by
    rw [← Real.sin_two_mul, hDouble, Real.sin_pi_div_two_sub, Real.cos_neg]
  have hScale : (Real.tan angle)⁻¹ * ((1 / Real.cos angle ^ 2) * (1 / 2)) =
      mercatorScale latitude := by
    rw [mercatorScale, hIdentity, Real.tan_eq_sin_div_cos]
    field_simp [hSin.ne', hCos.ne']
  rw [← hScale]
  have hRadius := hasDerivAt_const_mul (x := Real.log (Real.tan angle)) radius
  exact hRadius.comp latitude hLog

private theorem hasFDerivAt_cylindrical {y : ℝ → ℝ} {radius north : ℝ} {p : ℝ × ℝ}
    (hy : HasDerivAt y north p.2) :
    HasFDerivAt (fun q : ℝ × ℝ => (radius * q.1, y q.2))
      (cylindricalDifferential radius north) p :=
  (hasFDerivAt_fst.const_smul radius).prodMk (hy.comp_hasFDerivAt p hasFDerivAt_snd)

theorem hasFDerivAt_mercator (radius : ℝ) {p : ℝ × ℝ} (h : MercatorLatitude p.2) :
    HasFDerivAt (mercator radius)
      (cylindricalDifferential radius (radius * mercatorScale p.2)) p :=
  hasFDerivAt_cylindrical (hasDerivAt_mercatorNorthing radius h)

theorem mercator_tangent_inner (radius : ℝ) {p : ℝ × ℝ} (h : MercatorLatitude p.2)
    (u v : ℝ × ℝ) :
    planeTangentInner (fderiv ℝ (mercator radius) p u) (fderiv ℝ (mercator radius) p v) =
      mercatorScale p.2 ^ 2 * sphereTangentInner radius p.2 u v := by
  rw [(hasFDerivAt_mercator radius h).fderiv]
  simp only [planeTangentInner, cylindricalDifferential, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mercatorScale, sphereTangentInner]
  field_simp [(Real.cos_pos_of_mem_Ioo h).ne']

private theorem mercatorLatitude_of_abs_le {latitude cutoff : ℝ}
    (hCutoff : cutoff < Real.pi / 2) (h : |latitude| ≤ cutoff) : MercatorLatitude latitude :=
  abs_lt.mp (h.trans_lt hCutoff)

theorem mercatorScale_bounds {latitude cutoff : ℝ} (hCutoff : cutoff < Real.pi / 2)
    (h : |latitude| ≤ cutoff) :
    1 ≤ mercatorScale latitude ∧ mercatorScale latitude ≤ mercatorScale cutoff := by
  have hCutoffNonneg := (abs_nonneg latitude).trans h
  have hCutoffDomain : MercatorLatitude cutoff :=
    mercatorLatitude_of_abs_le hCutoff (by rw [abs_of_nonneg hCutoffNonneg])
  have hCosPos := Real.cos_pos_of_mem_Ioo (mercatorLatitude_of_abs_le hCutoff h)
  have hCosCutoffPos := Real.cos_pos_of_mem_Ioo hCutoffDomain
  have hCosLe : Real.cos cutoff ≤ Real.cos latitude := by
    rw [← Real.cos_abs latitude]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg latitude) (by linarith [Real.pi_pos]) h
  exact ⟨(one_le_inv₀ hCosPos).2 (Real.cos_le_one _),
    (inv_le_inv₀ hCosPos hCosCutoffPos).2 hCosLe⟩

theorem mercator_meridional_dist_le {radius cutoff φ₁ φ₂ : ℝ} (hRadius : 0 < radius)
    (hCutoff : cutoff < Real.pi / 2) (h₁ : |φ₁| ≤ cutoff) (h₂ : |φ₂| ≤ cutoff) :
    |mercatorNorthing radius φ₂ - mercatorNorthing radius φ₁| ≤
      mercatorScale cutoff * (radius * |φ₂ - φ₁|) := by
  have hDeriv (t : ℝ) (ht : t ∈ Set.Icc (-cutoff) cutoff) :=
    hasDerivAt_mercatorNorthing radius (mercatorLatitude_of_abs_le hCutoff (abs_le.mpr ht))
  have hBound (t : ℝ) (ht : t ∈ Set.Icc (-cutoff) cutoff) :
      ‖deriv (mercatorNorthing radius) t‖ ≤ radius * mercatorScale cutoff := by
    obtain ⟨hScale, hScaleLe⟩ := mercatorScale_bounds hCutoff (abs_le.mpr ht)
    rw [(hDeriv t ht).deriv, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hRadius.le (zero_le_one.trans hScale))]
    exact mul_le_mul_of_nonneg_left hScaleLe hRadius.le
  have hDist := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hDeriv t ht).differentiableAt) hBound (convex_Icc (-cutoff) cutoff)
    (abs_le.mp h₁) (abs_le.mp h₂)
  simpa only [Real.norm_eq_abs, mul_assoc, mul_left_comm radius] using hDist

theorem hasFDerivAt_lambert (radius : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (lambert radius) (cylindricalDifferential radius (radius * Real.cos p.2)) p :=
  hasFDerivAt_cylindrical ((Real.hasDerivAt_sin p.2).const_mul radius)

theorem lambert_jacobian (radius : ℝ) (p : ℝ × ℝ) :
    coordinateJacobian (fderiv ℝ (lambert radius) p) = sphereAreaDensity radius p.2 := by
  rw [(hasFDerivAt_lambert radius p).fderiv]
  simp [coordinateJacobian, cylindricalDifferential, sphereAreaDensity, smul_eq_mul, pow_two,
    mul_assoc]

theorem lambert_pole_jacobian (radius longitude : ℝ) :
    coordinateJacobian (fderiv ℝ (lambert radius) (longitude, Real.pi / 2)) = 0 ∧
      coordinateJacobian (fderiv ℝ (lambert radius) (longitude, -(Real.pi / 2))) = 0 := by
  simp [lambert_jacobian, sphereAreaDensity, Real.cos_pi_div_two, Real.cos_neg]

end Silmaril.Proofs.Science.Geodesy.Projections
