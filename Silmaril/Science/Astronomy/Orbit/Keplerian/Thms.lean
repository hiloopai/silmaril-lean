module

public import Silmaril.Science.Astronomy.Orbit.Keplerian.Defs
import Silmaril.Proofs.Science.Astronomy.Orbit.Keplerian.State

public section

namespace Silmaril.Science.Astronomy.Orbit.Keplerian

variable {BodyId : Type*} {context : Context BodyId}

theorem Elements.semilatusRectum_pos (elements : Elements context) :
    0 < elements.semilatusRectum :=
  Proofs.Science.Astronomy.Orbit.Keplerian.semilatusRectum_pos elements

theorem Elements.radiusDenominator_pos (elements : Elements context) :
    0 < 1 + elements.eccentricity * Real.cos elements.trueAnomaly :=
  Proofs.Science.Astronomy.Orbit.Keplerian.radiusDenominator_pos elements

/-- The forward state has phase-independent specific angular momentum.
The scale is in km²/s and the sign follows the positive orbital normal. -/
theorem Elements.angularMomentum_toState (elements : Elements context) :
    elements.toState.position.cross elements.toState.velocity =
      (elements.semilatusRectum * Real.sqrt (context.mu / elements.semilatusRectum)) •
        elements.orbitalNormal :=
  Proofs.Science.Astronomy.Orbit.Keplerian.angularMomentum_toState elements

/-- Changing the three cyclic elements by whole turns preserves both state vectors. -/
theorem Elements.toState_add_turns (elements : Elements context) (node periapsis anomaly : ℤ) :
    ({ elements with
        ascendingNode := elements.ascendingNode + node * (2 * Real.pi)
        argumentOfPeriapsis := elements.argumentOfPeriapsis + periapsis * (2 * Real.pi)
        trueAnomaly := elements.trueAnomaly + anomaly * (2 * Real.pi) }).toState =
      elements.toState := by
  simp only [Elements.toState, Elements.fromPerifocal, Elements.inOrbitPlane,
    Elements.semilatusRectum, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

end Silmaril.Science.Astronomy.Orbit.Keplerian
