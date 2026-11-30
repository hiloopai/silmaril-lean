module

public import Silmaril.Science.Astronomy.Orbit.Keplerian.Defs
import Silmaril.Prelude.Vec3.Thms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Science.Astronomy.Orbit.Keplerian

open Silmaril.Science.Astronomy.Orbit.Keplerian

variable {BodyId : Type*} {context : Context BodyId}

theorem semilatusRectum_pos (elements : Elements context) : 0 < elements.semilatusRectum := by
  have he := elements.eccentricity_range
  exact mul_pos elements.semiMajorAxis_pos (by nlinarith [mul_pos he.1 (sub_pos.mpr he.2)])

theorem radiusDenominator_pos (elements : Elements context) :
    0 < 1 + elements.eccentricity * Real.cos elements.trueAnomaly := by
  have he := elements.eccentricity_range
  have hc : 0 ≤ 1 + Real.cos elements.trueAnomaly := by
    linarith [Real.neg_one_le_cos elements.trueAnomaly]
  nlinarith [mul_nonneg he.1.le hc]

private theorem cross_inOrbitPlane (elements : Elements context) (x y u v : ℝ) :
    (elements.inOrbitPlane x y).cross (elements.inOrbitPlane u v) =
      (x * v - y * u) • elements.orbitalNormal := by
  rw [← Vec3.mk_xyz ((x * v - y * u) • elements.orbitalNormal), Vec3.cross_eq]
  apply Matrix.vec3_eq <;>
    simp only [Elements.inOrbitPlane, Elements.orbitalNormal, Vec3.x, Vec3.y, Vec3.z,
      Vec3.mk_apply_zero, Vec3.mk_apply_one, Vec3.mk_apply_two, Pi.smul_apply, smul_eq_mul]
  · ring
  · ring
  · linear_combination
      (x * v - y * u) * Real.cos elements.inclination *
        Real.sin_sq_add_cos_sq elements.ascendingNode

private theorem cross_fromPerifocal (elements : Elements context) (x y u v : ℝ) :
    (elements.fromPerifocal x y).cross (elements.fromPerifocal u v) =
      (x * v - y * u) • elements.orbitalNormal := by
  simp only [Elements.fromPerifocal, cross_inOrbitPlane]
  congr 1
  linear_combination (x * v - y * u) * Real.sin_sq_add_cos_sq elements.argumentOfPeriapsis

private theorem cross_scaled (s t : ℝ) (u v : Vec3 ℝ) :
    (s • u).cross (t • v) = (s * t) • u.cross v := by
  change crossProduct (s • u) (t • v) = (s * t) • crossProduct u v
  simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm t s]

theorem angularMomentum_toState (elements : Elements context) :
    elements.toState.position.cross elements.toState.velocity =
      (elements.semilatusRectum * Real.sqrt (context.mu / elements.semilatusRectum)) •
        elements.orbitalNormal := by
  unfold Elements.toState
  rw [cross_scaled, cross_fromPerifocal, smul_smul]
  have determinant :
      Real.cos elements.trueAnomaly * (elements.eccentricity + Real.cos elements.trueAnomaly) -
        Real.sin elements.trueAnomaly * (-Real.sin elements.trueAnomaly) =
      1 + elements.eccentricity * Real.cos elements.trueAnomaly := by
    linear_combination Real.sin_sq_add_cos_sq elements.trueAnomaly
  rw [determinant]
  congr 1
  have h := (radiusDenominator_pos elements).ne'
  rw [mul_right_comm, div_mul_cancel₀ _ h]

end Silmaril.Proofs.Science.Astronomy.Orbit.Keplerian
