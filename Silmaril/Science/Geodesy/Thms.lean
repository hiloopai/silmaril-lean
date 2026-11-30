module

public import Silmaril.Science.Geodesy.Defs
public import Silmaril.Prelude.Geometry3.Thms
import Silmaril.Proofs.Science.Geodesy.Coordinates

public section

namespace Silmaril.Science.Geodesy

theorem Longitude.normalize_eq_iff (x y : Radians) :
    normalize x = normalize y ↔ PeriodicEquivalent x y :=
  Proofs.Science.Geodesy.normalize_eq_iff x y

@[simp] theorem Longitude.normalize_canonical (x : Longitude) : normalize x.angle = x :=
  Proofs.Science.Geodesy.normalize_canonical x

/-- Both signed representations of the antimeridian normalize to canonical `π`. -/
theorem Longitude.normalize_antimeridian :
    normalize ⟨-Real.pi⟩ = normalize ⟨Real.pi⟩ :=
  Proofs.Science.Geodesy.normalize_antimeridian

theorem GeodeticLocation.equivalence : Equivalence Equivalent :=
  Proofs.Science.Geodesy.locationEquivalence

theorem normalDirection_congr {p q : GeodeticLocation} (h : p.Equivalent q) :
    normalDirection p = normalDirection q :=
  Proofs.Science.Geodesy.normalDirection_congr h

theorem Ellipsoid.toBodyFixed_congr (e : Ellipsoid) {p q : GeodeticLocation}
    (h : p.Equivalent q) (offsetMeters : ℝ) :
    e.toBodyFixed p offsetMeters = e.toBodyFixed q offsetMeters :=
  Proofs.Science.Geodesy.ellipsoid_toBodyFixed_congr e h offsetMeters

theorem Sphere.toBodyFixed_congr (s : Sphere) {p q : GeodeticLocation}
    (h : p.Equivalent q) (offsetMeters : ℝ) :
    s.toBodyFixed p offsetMeters = s.toBodyFixed q offsetMeters := by
  simp only [Sphere.toBodyFixed, normalDirection_congr h]

theorem norm_normalDirection (p : GeodeticLocation) : Geometry3.norm (normalDirection p) = 1 :=
  Proofs.Science.Geodesy.norm_normalDirection p

theorem Ellipsoid.normalDenominator_bounds (e : Ellipsoid) (lat : Latitude .geodetic) :
    e.polarRadius ≤ e.normalDenominator lat ∧ e.normalDenominator lat ≤ e.equatorialRadius :=
  Proofs.Science.Geodesy.normalDenominator_bounds e lat

/-- The surface point lies on the prescribed oblate ellipsoid. -/
theorem Ellipsoid.surface_levelSet (e : Ellipsoid) (p : GeodeticLocation) :
    let q := e.surfaceBodyFixed p
    (q.x / e.equatorialRadius) ^ 2 + (q.y / e.equatorialRadius) ^ 2 +
      (q.z / e.polarRadius) ^ 2 = 1 :=
  Proofs.Science.Geodesy.surface_levelSet e p

/-- Half the level-set gradient is the specified normal scaled by the reciprocal
of the positive denominator. -/
theorem Ellipsoid.surface_scaledNormal (e : Ellipsoid) (p : GeodeticLocation) :
    let q := e.surfaceBodyFixed p
    Vec3.mk (q.x / e.equatorialRadius ^ 2) (q.y / e.equatorialRadius ^ 2)
      (q.z / e.polarRadius ^ 2) =
        (e.normalDenominator p.latitude)⁻¹ • normalDirection p :=
  Proofs.Science.Geodesy.surface_scaledNormal e p

/-- Uniform Euclidean displacement in metres at matched geodetic coordinates and offset. -/
theorem Ellipsoid.sameGeodeticCoordinates_distance_le (e : Ellipsoid) (p : GeodeticLocation)
    (h : ℝ) :
    Geometry3.distance (e.sameGeodeticCoordinates p h).1 (e.sameGeodeticCoordinates p h).2 ≤
      2 * (e.equatorialRadius - e.polarRadius) :=
  Proofs.Science.Geodesy.sameGeodeticCoordinates_distance_le e p h

/-- The orthometric residual in the height relation is exactly the supplied undulation error. -/
theorem orthometric_residual_eq {datum : GeodeticDatum} {vertical : VerticalDatum datum}
    (h : OrthometricHeight vertical) (reference supplied : Undulation vertical) :
    |((h.toEllipsoidal reference).toOrthometric supplied).meters - h.meters| =
      |supplied.meters - reference.meters| :=
  Proofs.Science.Geodesy.orthometric_residual_eq h reference supplied

theorem orthometric_residual_le {datum : GeodeticDatum} {vertical : VerticalDatum datum}
    (h : OrthometricHeight vertical) (reference supplied : Undulation vertical) {ε : ℝ}
    (hε : |supplied.meters - reference.meters| ≤ ε) :
    |((h.toEllipsoidal reference).toOrthometric supplied).meters - h.meters| ≤ ε :=
  (orthometric_residual_eq h reference supplied).trans_le hε

/-- A shared change of Cartesian chart preserves the original Euclidean metric. -/
theorem CartesianFrame.distance_ofBodyFixed (frame : CartesianFrame) (p q : Geometry3.Point) :
    Geometry3.distance (frame.ofBodyFixed p) (frame.ofBodyFixed q) = Geometry3.distance p q := by
  simp only [ofBodyFixed, Geometry3.distance_add_right, Geometry3.distance_transform]

theorem Ellipsoid.primeMeridian_cartesian (e : Ellipsoid) (h : ℝ) :
    e.toBodyFixed ⟨Latitude.equator, Longitude.primeMeridian⟩ h =
      Vec3.mk (e.equatorialRadius + h) 0 0 :=
  Proofs.Science.Geodesy.primeMeridianRay_cartesian e h

@[simp] theorem Ellipsoid.heightOnPrimeMeridianRay_forward (e : Ellipsoid) (h : ℝ)
    (hh : -e.equatorialRadius < h) :
    e.heightOnPrimeMeridianRay (e.primeMeridianRay h hh) = h := by
  simp [heightOnPrimeMeridianRay, primeMeridianRay]

theorem Ellipsoid.heightOnPrimeMeridianRay_inDomain (e : Ellipsoid) (x : PrimeMeridianRay) :
    -e.equatorialRadius < e.heightOnPrimeMeridianRay x := by
  dsimp [heightOnPrimeMeridianRay]
  linarith [x.property]

@[simp] theorem Ellipsoid.primeMeridianRay_inverse (e : Ellipsoid) (x : PrimeMeridianRay) :
    e.primeMeridianRay (e.heightOnPrimeMeridianRay x) (e.heightOnPrimeMeridianRay_inDomain x) = x := by
  apply Subtype.ext
  simp [heightOnPrimeMeridianRay, primeMeridianRay]

end Silmaril.Science.Geodesy
