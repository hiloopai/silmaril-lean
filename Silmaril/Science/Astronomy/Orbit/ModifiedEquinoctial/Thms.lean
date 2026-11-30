module

public import Silmaril.Science.Astronomy.Orbit.ModifiedEquinoctial.Defs
import Silmaril.Proofs.Science.Astronomy.Orbit.ModifiedEquinoctial.Overlap

public section

namespace Silmaril.Science.Astronomy.Orbit.ModifiedEquinoctial

variable {BodyId : Type*} {context : Keplerian.Context BodyId}

theorem Elements.radius_pos (elements : Elements context) : 0 < elements.radius :=
  div_pos elements.p_pos elements.radiusDenominator_pos

/-- Both osculating charts give the same centre-relative position and velocity
on the regular elliptic domain, with the context held fixed. -/
theorem toState_ofKeplerian (elements : Keplerian.Elements context) :
    (ofKeplerian elements).toState = elements.toState :=
  Proofs.Science.Astronomy.Orbit.ModifiedEquinoctial.toState_ofKeplerian elements

/-- Whole turns preserve the complete snapshot, including the velocity. -/
theorem Elements.toState_addTurns (elements : Elements context) (turns : ℤ) :
    (elements.addTurns turns).toState = elements.toState := by
  simp only [Elements.toState, Elements.addTurns, Elements.radius, Elements.inPlane,
    radiusDenominator, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

end Silmaril.Science.Astronomy.Orbit.ModifiedEquinoctial
