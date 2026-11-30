module

import Silmaril.Science.Astronomy.Orbit.ModifiedEquinoctial.Thms
import Silmaril.Prelude.Vec3.Thms
import Mathlib.Tactic.NormNum

namespace Silmaril.Science.Astronomy.Orbit.ModifiedEquinoctial.Tests

noncomputable section

private def context : Keplerian.Context Bool where
  target := true
  centre := false
  target_ne_centre := by decide
  epoch := ⟨0⟩
  mu := 16
  mu_pos := by norm_num

-- Circle in the xy plane moving toward -x at y = 4. Neither periapsis nor
-- ascending node would be distinguished in the classical chart.
private def circularEquatorial : Elements context where
  p := 4
  f := 0
  g := 0
  h := 0
  k := 0
  longitude := Real.pi / 2
  p_pos := by norm_num
  radiusDenominator_pos := by norm_num [radiusDenominator]

example : circularEquatorial.toState.position = Vec3.mk 0 4 0 := by
  funext j
  fin_cases j <;> norm_num [Elements.toState, Elements.radius, radiusDenominator,
    Elements.inPlane, circularEquatorial, Pi.smul_apply, smul_eq_mul]

example : circularEquatorial.toState.velocity = Vec3.mk (-2) 0 0 := by
  have hs : Real.sqrt (context.mu / circularEquatorial.p) = 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    norm_num [context, circularEquatorial]
  show Real.sqrt (context.mu / circularEquatorial.p) •
      circularEquatorial.inPlane (-Real.sin circularEquatorial.longitude - circularEquatorial.g)
        (Real.cos circularEquatorial.longitude + circularEquatorial.f) = _
  rw [hs]
  funext j
  fin_cases j <;> norm_num [Elements.inPlane, circularEquatorial, Pi.smul_apply, smul_eq_mul]

example : (circularEquatorial.addTurns (-1)).toState = circularEquatorial.toState :=
  circularEquatorial.toState_addTurns (-1)

-- A tilted eccentric ellipse tests the signs of the k and velocity entries.
private def ellipse : Keplerian.Elements context where
  semiMajorAxis := 16 / 3
  eccentricity := 1 / 2
  inclination := Real.pi / 2
  ascendingNode := Real.pi / 2
  argumentOfPeriapsis := 0
  trueAnomaly := 0
  semiMajorAxis_pos := by norm_num
  eccentricity_range := by norm_num
  inclination_range := ⟨half_pos Real.pi_pos, div_lt_self Real.pi_pos (by norm_num)⟩

example : (ofKeplerian ellipse).toState.position = Vec3.mk 0 (8 / 3) 0 := by
  rw [toState_ofKeplerian]
  funext j
  fin_cases j <;> norm_num [Keplerian.Elements.toState, Keplerian.Elements.fromPerifocal,
    Keplerian.Elements.inOrbitPlane, Keplerian.Elements.semilatusRectum, ellipse,
    Pi.smul_apply, smul_eq_mul]

example : (ofKeplerian ellipse).toState.velocity = Vec3.mk 0 0 3 := by
  have hs : Real.sqrt (context.mu / (ofKeplerian ellipse).p) = 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    norm_num [context, ofKeplerian, Keplerian.Elements.semilatusRectum, ellipse]
  unfold Elements.toState
  dsimp only
  rw [hs]
  have hhalf : Real.pi / 2 / 2 = Real.pi / 4 := by rw [div_div]; norm_num
  funext j
  fin_cases j <;> norm_num [Elements.inPlane, ofKeplerian, ellipse, hhalf,
    Real.tan_pi_div_four, Pi.smul_apply, smul_eq_mul]

-- Hyperbolic periapsis is admitted, since w = 3 there.
private def hyperbolicPeriapsis : Elements context where
  p := 6
  f := 2
  g := 0
  h := 0
  k := 0
  longitude := 0
  p_pos := by norm_num
  radiusDenominator_pos := by norm_num [radiusDenominator]

example : hyperbolicPeriapsis.radius = 2 := by
  norm_num [hyperbolicPeriapsis, Elements.radius, radiusDenominator]

-- The parabolic infinite-radius direction and the negative-radius branch
-- of the hyperbola are both excluded by the strict guard.
example : ¬ 0 < radiusDenominator 1 0 Real.pi := by norm_num [radiusDenominator]
example : ¬ 0 < radiusDenominator 2 0 Real.pi := by norm_num [radiusDenominator]

end

end Silmaril.Science.Astronomy.Orbit.ModifiedEquinoctial.Tests
