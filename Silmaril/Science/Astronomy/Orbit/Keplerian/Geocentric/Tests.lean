module

import Silmaril.Science.Astronomy.Orbit.Keplerian.Geocentric.Thms
import Silmaril.Prelude.Geometry3.Thms
import Mathlib.Tactic.NormNum

namespace Silmaril.Science.Astronomy.Orbit.Keplerian.Geocentric.Tests

open Silmaril.Logic.Ephemeris

noncomputable section

private def satellites : EarthSignature := earthSatellites Bool

private def context (tdb : Epoch .tdb) : Context satellites.Body where
  target := some true
  centre := none
  target_ne_centre := by decide
  epoch := tdb
  mu := 1
  mu_pos := by norm_num

private def ellipse (tdb : Epoch .tdb) : Elements (context tdb) where
  semiMajorAxis := 4
  eccentricity := 1 / 2
  inclination := Real.pi / 2
  ascendingNode := 0
  argumentOfPeriapsis := 0
  trueAnomaly := 0
  semiMajorAxis_pos := by norm_num
  eccentricity_range := by norm_num
  inclination_range :=
    ⟨half_pos Real.pi_pos, div_lt_self Real.pi_pos (by norm_num)⟩

-- A synthetic right-handed coordinate cycle for testing orientation. The time
-- readings and their pairing are parameters throughout the fixture.
private def cycle : Geometry3.Euclidean3 ≃ₗᵢ[ℝ] Geometry3.Euclidean3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addRight (1 : Fin 3))

variable {sameInstant : Epoch .tt → Epoch .tdb → Epoch .ut1 → Prop}
  {tt : Epoch .tt} {tdb : Epoch .tdb} {ut1 : Epoch .ut1}

private def snapshot (paired : sameInstant tt tdb ut1) : Snapshot (context tdb) sameInstant where
  target := true
  centre_eq := rfl
  target_eq := rfl
  elements := ellipse tdb
  tt := tt
  ut1 := ut1
  paired := paired
  orient := cycle

private theorem oriented_position (paired : sameInstant tt tdb ut1) :
    Geometry3.transform (snapshot paired).orient (snapshot paired).elements.toState.position =
      Silmaril.Vec3.mk 0 2 0 := by
  have hpos : (ellipse tdb).toState.position = Silmaril.Vec3.mk 2 0 0 := by
    funext j
    fin_cases j <;> norm_num [Elements.toState, Elements.fromPerifocal, Elements.inOrbitPlane,
      Elements.semilatusRectum, ellipse, Pi.smul_apply, smul_eq_mul]
  change Geometry3.transform cycle (ellipse tdb).toState.position = _
  rw [hpos]
  funext i
  fin_cases i <;> rfl

example (paired : sameInstant tt tdb ut1) (earthPosition : Geometry3.Point) :
    ((snapshot paired).observation).value ((snapshot paired).model earthPosition) =
      Silmaril.Vec3.mk 0 2 0 :=
  ((snapshot paired).observation_value earthPosition).trans (oriented_position paired)

-- The y-coordinate reaches the bound. This holds for every Earth position
-- supplied in the chosen common axes and origin.
example (paired : sameInstant tt tdb ut1) (earthPosition : Geometry3.Point) :
    (ObservationAtom.inRegion (snapshot paired).observation (Region.axisUpper 1 2)).Holds
      ((snapshot paired).model earthPosition) := by
  rw [(snapshot paired).holds_iff, oriented_position paired]
  norm_num [Region.axisUpper, Geometry3.mem_halfspace, single_dotProduct]

example (paired : sameInstant tt tdb ut1) (earthPosition : Geometry3.Point) :
    ¬ (ObservationAtom.inRegion (snapshot paired).observation (Region.axisUpper 1 1)).Holds
      ((snapshot paired).model earthPosition) := by
  rw [(snapshot paired).holds_iff, oriented_position paired]
  norm_num [Region.axisUpper, Geometry3.mem_halfspace, single_dotProduct]

example (paired : sameInstant tt tdb ut1) {other : Epoch .tt} (different : other ≠ tt) :
    ¬ ∃ reading : (snapshot paired).TT, reading.val = other := by
  rintro ⟨reading, h⟩
  exact different (h.symm.trans reading.property)

example (paired : sameInstant tt tdb ut1) :
    ¬ ∃ target : (snapshot paired).signature.Target, target.val = false := by
  rintro ⟨target, h⟩
  exact Bool.false_ne_true (h.symm.trans target.property)

end

end Silmaril.Science.Astronomy.Orbit.Keplerian.Geocentric.Tests
