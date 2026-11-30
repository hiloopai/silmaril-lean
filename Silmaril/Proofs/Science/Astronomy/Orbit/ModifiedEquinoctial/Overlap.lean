module

public import Silmaril.Science.Astronomy.Orbit.ModifiedEquinoctial.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Science.Astronomy.Orbit.ModifiedEquinoctial

open Silmaril.Science.Astronomy.Orbit.ModifiedEquinoctial
open Silmaril.Science.Astronomy.Orbit
open Real (cos sin tan)

variable {BodyId : Type*} {context : Keplerian.Context BodyId}

private theorem halfAngle (i : ℝ) (hi : 0 < i ∧ i < Real.pi) :
    2 * tan (i / 2) / (1 + tan (i / 2) ^ 2) = sin i ∧
      2 * tan (i / 2) ^ 2 / (1 + tan (i / 2) ^ 2) = 1 - cos i := by
  set a := i / 2 with ha
  have hcos : 0 < cos a :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hi.1, Real.pi_pos], by linarith [hi.2]⟩
  have hd : 1 + (sin a / cos a) ^ 2 = 1 / cos a ^ 2 := by
    field_simp [hcos.ne']
    linarith only [Real.sin_sq_add_cos_sq a]
  have hdouble : 2 * a = i := by rw [ha]; ring
  rw [← hdouble, Real.sin_two_mul, Real.cos_two_mul_eq_one_sub, Real.tan_eq_sin_div_cos, hd]
  constructor
  · field_simp [hcos.ne']
  · field_simp [hcos.ne']
    ring

private theorem inPlane_ofKeplerian (el : Keplerian.Elements context) (x y : ℝ) :
    (ofKeplerian el).inPlane x y =
      el.inOrbitPlane (cos el.ascendingNode * x + sin el.ascendingNode * y)
        (-sin el.ascendingNode * x + cos el.ascendingNode * y) := by
  simp only [Elements.inPlane, ofKeplerian, Keplerian.Elements.inOrbitPlane]
  have hn := Real.sin_sq_add_cos_sq el.ascendingNode
  obtain ⟨hs, hc⟩ := halfAngle el.inclination el.inclination_range
  set t := tan (el.inclination / 2)
  set s := sin el.ascendingNode
  set c := cos el.ascendingNode
  have hq : 1 + (t * c) ^ 2 + (t * s) ^ 2 = 1 + t ^ 2 := by
    linear_combination t ^ 2 * hn
  rw [hq]
  simp only [div_eq_mul_inv] at hs hc ⊢
  apply Matrix.vec3_eq
  · linear_combination -s * (s * x - c * y) * hc - x * hn
  · linear_combination c * (s * x - c * y) * hc - y * hn
  · linear_combination -(s * x - c * y) * hs

private theorem fromPerifocal_ofKeplerian (el : Keplerian.Elements context) (x y : ℝ) :
    let b := el.ascendingNode + el.argumentOfPeriapsis
    (ofKeplerian el).inPlane (cos b * x - sin b * y) (sin b * x + cos b * y) =
      el.fromPerifocal x y := by
  dsimp only
  rw [inPlane_ofKeplerian]
  unfold Keplerian.Elements.fromPerifocal
  congr 1 <;> rw [Real.cos_add, Real.sin_add]
  · linear_combination (cos el.argumentOfPeriapsis * x - sin el.argumentOfPeriapsis * y) *
      Real.sin_sq_add_cos_sq el.ascendingNode
  · linear_combination (sin el.argumentOfPeriapsis * x + cos el.argumentOfPeriapsis * y) *
      Real.sin_sq_add_cos_sq el.ascendingNode

theorem toState_ofKeplerian (el : Keplerian.Elements context) :
    (ofKeplerian el).toState = el.toState := by
  let b := el.ascendingNode + el.argumentOfPeriapsis
  let v := el.trueAnomaly
  let e := el.eccentricity
  have hp : (ofKeplerian el).inPlane (cos (b + v)) (sin (b + v)) =
      el.fromPerifocal (cos v) (sin v) := by
    simpa only [Real.cos_add b v, Real.sin_add b v] using
      fromPerifocal_ofKeplerian el (cos v) (sin v)
  have hx : -sin (b + v) - e * sin b = cos b * (-sin v) - sin b * (e + cos v) := by
    rw [Real.sin_add]
    ring
  have hy : cos (b + v) + e * cos b = sin b * (-sin v) + cos b * (e + cos v) := by
    rw [Real.cos_add]
    ring
  have hv : (ofKeplerian el).inPlane (-sin (b + v) - e * sin b) (cos (b + v) + e * cos b) =
      el.fromPerifocal (-sin v) (e + cos v) := by
    rw [hx, hy]
    exact fromPerifocal_ofKeplerian el (-sin v) (e + cos v)
  unfold Elements.toState Keplerian.Elements.toState Elements.radius
  change
    Keplerian.RelativeState.mk
      ((el.semilatusRectum / radiusDenominator (e * cos b) (e * sin b) (b + v)) •
        (ofKeplerian el).inPlane (cos (b + v)) (sin (b + v)))
      (Real.sqrt (context.mu / el.semilatusRectum) •
        (ofKeplerian el).inPlane (-sin (b + v) - e * sin b) (cos (b + v) + e * cos b)) = _
  rw [radiusDenominator_fromClassical, hp, hv]

end Silmaril.Proofs.Science.Astronomy.Orbit.ModifiedEquinoctial
