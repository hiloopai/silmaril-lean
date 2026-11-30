module

public import Silmaril.Science.Astronomy.Orbit.Keplerian.Geocentric.Defs
import Silmaril.Logic.Ephemeris.Thms

public section

namespace Silmaril.Science.Astronomy.Orbit.Keplerian.Geocentric

open Silmaril.Logic.Ephemeris

variable {S : EarthSignature} {context : Context S.Body}
  {sameInstant : Epoch .tt → Epoch .tdb → Epoch .ut1 → Prop}

/-- The absolute Earth position cancels before orientation is applied. -/
theorem Snapshot.observation_value (snapshot : Snapshot context sameInstant)
    (earthPosition : Geometry3.Point) :
    snapshot.observation.value (snapshot.model earthPosition) =
      Geometry3.transform snapshot.orient snapshot.elements.toState.position :=
  Model.ofEarthRelative_earthFixed (fun _ => earthPosition)
    (fun _ _ => snapshot.elements.toState.position) (fun _ _ => Geometry3.transform snapshot.orient)
    (⟨snapshot.target, rfl⟩ : snapshot.signature.Target) (⟨snapshot.tt, rfl⟩ : snapshot.TT)
    (⟨snapshot.ut1, rfl⟩ : snapshot.UT1)

/-- Evaluate an observation atom against a region in the calibrated Earth-fixed axes. -/
theorem Snapshot.holds_iff (snapshot : Snapshot context sameInstant) (earthPosition : Geometry3.Point)
    (region : Region .earthFixed) :
    (ObservationAtom.inRegion snapshot.observation region).Holds (snapshot.model earthPosition) ↔
      Geometry3.transform snapshot.orient snapshot.elements.toState.position ∈ region.points := by
  change snapshot.observation.value (snapshot.model earthPosition) ∈ region.points ↔ _
  rw [snapshot.observation_value]

end Silmaril.Science.Astronomy.Orbit.Keplerian.Geocentric
