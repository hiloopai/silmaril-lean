module

public import Silmaril.Science.Astronomy.Lunar.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

open InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace

namespace Silmaril.Proofs.Science.Astronomy.Lunar

open Silmaril.Science.Astronomy Silmaril.Science.Astronomy.Lunar

section Geometry

variable {V : Type*} [NormedAddCommGroup V]

private theorem relativeVector_error {a a' b b' : V} {ea eb : ℝ}
    (ha : ‖a' - a‖ ≤ ea) (hb : ‖b' - b‖ ≤ eb) :
    ‖(a' - b') - (a - b)‖ ≤ ea + eb := by
  have h : (a' - b') - (a - b) = (a' - a) - (b' - b) := by abel
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

public theorem vector_error_of_time {reference atModelTime approx : V}
    {truncation rate dayOffset : ℝ}
    (htruncation : ‖approx - atModelTime‖ ≤ truncation)
    (hdrift : ‖atModelTime - reference‖ ≤ rate * |dayOffset|) :
    ‖approx - reference‖ ≤ timeError truncation rate dayOffset := by
  calc
    ‖approx - reference‖ ≤ ‖approx - atModelTime‖ + ‖atModelTime - reference‖ := by
      simpa only [dist_eq_norm] using dist_triangle approx atModelTime reference
    _ ≤ timeError truncation rate dayOffset := add_le_add htruncation hdrift

variable [InnerProductSpace ℝ V]

private theorem normalize_error {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖normalize y - normalize x‖ ≤ 2 * ‖y - x‖ / ‖x‖ := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h :
      ‖x‖ • (normalize y - normalize x) =
        (y - x) + (‖x‖ - ‖y‖) • normalize y := by
    rw [smul_sub, norm_smul_normalize, sub_smul, norm_smul_normalize]
    abel
  apply (le_div_iff₀ hxnorm).2
  rw [mul_comm, ← Real.norm_of_nonneg hxnorm.le, ← norm_smul, h]
  calc
    ‖y - x + (‖x‖ - ‖y‖) • normalize y‖ ≤
        ‖y - x‖ + |‖x‖ - ‖y‖| := by
      simpa [norm_smul, Real.norm_eq_abs, norm_normalize hy] using
        norm_add_le (y - x) ((‖x‖ - ‖y‖) • normalize y)
    _ ≤ 2 * ‖y - x‖ := by
      have hnorm := abs_norm_sub_norm_le x y
      rw [norm_sub_rev] at hnorm
      linarith

private theorem angle_le_chord {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y ≤ (Real.pi / 2) * ‖x - y‖ := by
  have hangle := angle_nonneg x y
  have hcos := Real.cos_le_one_sub_mul_cos_sq
    (show |angle x y| ≤ Real.pi by simpa [abs_of_nonneg hangle] using angle_le_pi x y)
  have hnorm := norm_sub_sq_real x y
  rw [hx, hy, inner_eq_cos_angle_of_norm_eq_one hx hy] at hnorm
  have hsq : (angle x y / Real.pi) ^ 2 ≤ (‖x - y‖ / 2) ^ 2 := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity : 0 < Real.pi ^ 2)
      (by norm_num : 0 < (2 : ℝ) ^ 2)]
    have hscaled := mul_le_mul_of_nonneg_right hcos (sq_nonneg Real.pi)
    rw [sub_mul, one_mul, mul_right_comm (2 / Real.pi ^ 2), div_mul_cancel₀ _ (by positivity)] at hscaled
    nlinarith [congrArg (fun z : ℝ => z * Real.pi ^ 2) hnorm]
  have hdiv := (sq_le_sq₀ (by positivity : 0 ≤ angle x y / Real.pi)
    (by positivity : 0 ≤ ‖x - y‖ / 2)).1 hsq
  calc
    angle x y ≤ (‖x - y‖ / 2) * Real.pi := (div_le_iff₀ Real.pi_pos).1 hdiv
    _ = (Real.pi / 2) * ‖x - y‖ := by ring

private theorem angle_le_vector_error {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    angle x y ≤ Real.pi * (‖y - x‖ / ‖x‖) := by
  have h := angle_le_chord (norm_normalize hy) (norm_normalize hx)
  rw [angle_normalize_left, angle_normalize_right, angle_comm y x] at h
  calc
    angle x y ≤ (Real.pi / 2) * ‖normalize y - normalize x‖ := h
    _ ≤ (Real.pi / 2) * (2 * ‖y - x‖ / ‖x‖) :=
      mul_le_mul_of_nonneg_left (normalize_error hx hy) (by positivity)
    _ = _ := by ring

private theorem angle_error {x y x' y' : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx' : x' ≠ 0) (hy' : y' ≠ 0) :
    |angle x' y' - angle x y| ≤ Real.pi * (‖x' - x‖ / ‖x‖ + ‖y' - y‖ / ‖y‖) := by
  have hxerr := angle_le_vector_error hx hx'
  have hyerr := angle_le_vector_error hy hy'
  have hf₁ := angle_le_angle_add_angle x' x y'
  have hf₂ := angle_le_angle_add_angle x y y'
  have hb₁ := angle_le_angle_add_angle x x' y
  have hb₂ := angle_le_angle_add_angle x' y' y
  rw [angle_comm x' x] at hf₁
  rw [angle_comm y' y] at hb₂
  rw [abs_le, mul_add]
  constructor <;> linarith

end Geometry

variable {frame : Frame} {scale approxScale : Scale}
  {epoch atModelEpoch : Epoch scale} {approxEpoch : Epoch approxScale}
  {reference : Positions frame epoch} {atModelTime : Positions frame atModelEpoch}
  {approx : Positions frame approxEpoch}

public theorem phaseAngle_error {error : Body → ℝ}
    (hrE : reference.moonToEarth ≠ 0) (hrS : reference.moonToSun ≠ 0)
    (haE : approx.moonToEarth ≠ 0) (haS : approx.moonToSun ≠ 0)
    (h : ∀ body, ‖approx.position body - reference.position body‖ ≤ error body) :
    |phaseAngle approx - phaseAngle reference| ≤ Real.pi * phaseRayError reference error := by
  apply (angle_error hrE hrS haE haS).trans
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  exact add_le_add
    (div_le_div_of_nonneg_right (relativeVector_error (h .earth) (h .moon)) (norm_nonneg _))
    (div_le_div_of_nonneg_right (relativeVector_error (h .sun) (h .moon)) (norm_nonneg _))

public theorem phaseAngle_error_of_time {truncation rate : Body → ℝ}
    (hrE : reference.moonToEarth ≠ 0) (hrS : reference.moonToSun ≠ 0)
    (haE : approx.moonToEarth ≠ 0) (haS : approx.moonToSun ≠ 0)
    (htruncation : ∀ body, ‖approx.position body - atModelTime.position body‖ ≤ truncation body)
    (hdrift : ∀ body, ‖atModelTime.position body - reference.position body‖ ≤
      rate body * |atModelEpoch.days - epoch.days|) :
    |phaseAngle approx - phaseAngle reference| ≤ Real.pi * phaseRayError reference
      (fun body => timeError (truncation body) (rate body) (atModelEpoch.days - epoch.days)) :=
  phaseAngle_error hrE hrS haE haS fun body =>
    vector_error_of_time (htruncation body) (hdrift body)

public theorem illuminatedFraction_error {bound : ℝ}
    (h : |phaseAngle approx - phaseAngle reference| ≤ bound) :
    |illuminatedFraction approx - illuminatedFraction reference| ≤ bound / 2 := by
  unfold illuminatedFraction
  rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right ((Real.abs_cos_sub_cos_le _ _).trans h) (by norm_num)

end Silmaril.Proofs.Science.Astronomy.Lunar
