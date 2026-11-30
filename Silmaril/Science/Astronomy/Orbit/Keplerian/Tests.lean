module

import Silmaril.Science.Astronomy.Orbit.Keplerian.Thms
import Silmaril.Prelude.Vec3.Thms
import Mathlib.Tactic.NormNum

namespace Silmaril.Science.Astronomy.Orbit.Keplerian.Tests

noncomputable section

private def context : Context Bool where
  target := true
  centre := false
  target_ne_centre := by decide
  epoch := ⟨0⟩
  mu := 5
  mu_pos := by norm_num

private def ellipse : Elements context where
  semiMajorAxis := 5
  eccentricity := 3 / 5
  inclination := Real.pi / 2
  ascendingNode := 0
  argumentOfPeriapsis := 0
  trueAnomaly := 0
  semiMajorAxis_pos := by norm_num
  eccentricity_range := by norm_num
  inclination_range :=
    ⟨half_pos Real.pi_pos, div_lt_self Real.pi_pos (by norm_num)⟩

private theorem sqrt_speed : Real.sqrt (context.mu / ellipse.semilatusRectum) = 5 / 4 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  congr 1
  norm_num [context, ellipse, Elements.semilatusRectum]

example : ellipse.semilatusRectum = 16 / 5 := by
  norm_num [ellipse, Elements.semilatusRectum]

example : ellipse.toState.position = Silmaril.Vec3.mk 2 0 0 := by
  funext j
  fin_cases j <;> norm_num [Elements.toState, Elements.fromPerifocal, Elements.inOrbitPlane,
    Elements.semilatusRectum, ellipse, Pi.smul_apply, smul_eq_mul]

example : ellipse.toState.velocity = Silmaril.Vec3.mk 0 0 2 := by
  show Real.sqrt (context.mu / ellipse.semilatusRectum) •
    ellipse.fromPerifocal (-Real.sin ellipse.trueAnomaly)
      (ellipse.eccentricity + Real.cos ellipse.trueAnomaly) = Silmaril.Vec3.mk 0 0 2
  rw [sqrt_speed]
  funext j
  fin_cases j <;> norm_num [Elements.fromPerifocal, Elements.inOrbitPlane,
    ellipse, Pi.smul_apply, smul_eq_mul]

private def quarterTurn : Elements context :=
  { ellipse with trueAnomaly := Real.pi / 2 }

example : quarterTurn.toState.velocity = Silmaril.Vec3.mk (-5 / 4) 0 (3 / 4) := by
  show Real.sqrt (context.mu / ellipse.semilatusRectum) •
    quarterTurn.fromPerifocal (-Real.sin quarterTurn.trueAnomaly)
      (quarterTurn.eccentricity + Real.cos quarterTurn.trueAnomaly) =
    Silmaril.Vec3.mk (-5 / 4) 0 (3 / 4)
  rw [sqrt_speed]
  funext j
  fin_cases j <;> norm_num [Elements.fromPerifocal, Elements.inOrbitPlane,
    quarterTurn, ellipse, Pi.smul_apply, smul_eq_mul]

example : ellipse.toState.position.cross ellipse.toState.velocity = Silmaril.Vec3.mk 0 (-4) 0 := by
  rw [ellipse.angularMomentum_toState, sqrt_speed]
  funext j
  fin_cases j <;> norm_num [Elements.semilatusRectum, Elements.orbitalNormal,
    ellipse, Pi.smul_apply, smul_eq_mul]

example : ({ ellipse with trueAnomaly := ellipse.trueAnomaly + (1 : ℤ) * (2 * Real.pi) }).toState =
    ellipse.toState := by
  simpa using ellipse.toState_add_turns 0 0 1

example (elements : Elements context) : elements.eccentricity ≠ 0 :=
  elements.eccentricity_range.1.ne'

example (elements : Elements context) : elements.eccentricity ≠ 1 :=
  elements.eccentricity_range.2.ne

example (elements : Elements context) : elements.inclination ≠ 0 ∧ elements.inclination ≠ Real.pi :=
  ⟨elements.inclination_range.1.ne', elements.inclination_range.2.ne⟩

end

end Silmaril.Science.Astronomy.Orbit.Keplerian.Tests
