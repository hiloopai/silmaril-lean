module

public import Silmaril.Science.Astronomy.Orbit.Keplerian.Defs
public import Silmaril.Logic.Ephemeris.Defs

/-! # One Earth-centred Keplerian observation

Logic.Ephemeris accepts total functions on caller-chosen domains. This bridge
uses singleton domains for the supported TT and UT1 readings and for the
named target. The underlying Earth signature fixes the meaning of the centre
and identifies the chart target. Each new instant requires its own snapshot.

The caller supplies a joint same-instant relation on TT, TDB and UT1 and
evidence for the readings used. The TDB argument is the chart epoch.
The axes calibration must map the chart's right-handed ICRS-oriented
displacements to Earth-fixed axes at that instant, accounting for any
alignment to the celestial axes of the orientation provider. Both frames
use kilometres. The linear isometry preserves lengths and the origin of
displacements. Physical calibration and validity of the same-instant
relation belong to the caller.

The supplied absolute Earth position is in the chart's axes and kilometres
relative to the chosen common origin. This adapter concerns geometric
positions. Propagation, apparent-place corrections and timing or orientation
error estimates are outside the contract.
-/

@[expose] public section

namespace Silmaril.Science.Astronomy.Orbit.Keplerian.Geocentric

open Silmaril.Logic.Ephemeris

/-- A chart snapshot with the identities and same-instant inputs of one observation. -/
structure Snapshot {S : EarthSignature} (context : Context S.Body)
    (sameInstant : Epoch .tt → Epoch .tdb → Epoch .ut1 → Prop) where
  target : S.Target
  centre_eq : context.centre = S.earth
  target_eq : context.target = some target
  elements : Elements context
  tt : Epoch .tt
  ut1 : Epoch .ut1
  paired : sameInstant tt context.epoch ut1
  orient : Geometry3.Euclidean3 ≃ₗᵢ[ℝ] Geometry3.Euclidean3

variable {S : EarthSignature} {context : Context S.Body}
  {sameInstant : Epoch .tt → Epoch .tdb → Epoch .ut1 → Prop}

/-- The only supported position epoch. -/
abbrev Snapshot.TT (snapshot : Snapshot context sameInstant) :=
  {tt : Epoch .tt // tt = snapshot.tt}

/-- The only supported Earth-rotation reading. -/
abbrev Snapshot.UT1 (snapshot : Snapshot context sameInstant) :=
  {ut1 : Epoch .ut1 // ut1 = snapshot.ut1}

/-- Restrict the original target names to the one present in the chart. Earth
keeps its distinguished role. -/
def Snapshot.signature (snapshot : Snapshot context sameInstant) : EarthSignature :=
  ⟨{target : S.Target // target = snapshot.target}⟩

/-- Present the Earth and the chart target at their single supported instant. -/
noncomputable def Snapshot.model (snapshot : Snapshot context sameInstant)
    (earthPosition : Geometry3.Point) :
    Model snapshot.signature.Body snapshot.TT snapshot.UT1 :=
  Model.ofEarthRelative (fun _ => earthPosition) (fun _ _ => snapshot.elements.toState.position)
    (fun _ _ => Geometry3.transform snapshot.orient)

/-- Query the named target relative to Earth with the paired TT and UT1 readings. -/
def Snapshot.observation (snapshot : Snapshot context sameInstant) :
    Observation snapshot.signature.Body snapshot.TT snapshot.UT1 .earthFixed :=
  Observation.geocentric snapshot.signature ⟨snapshot.target, rfl⟩
    ⟨snapshot.tt, rfl⟩ ⟨snapshot.ut1, rfl⟩

end Silmaril.Science.Astronomy.Orbit.Keplerian.Geocentric
