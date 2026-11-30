module

public import Silmaril.Science.Astronomy.Solar.Defs
import Silmaril.Proofs.Science.Astronomy.Solar.Orbit
import Silmaril.Proofs.Science.Astronomy.Solar.Propagation
import Silmaril.Proofs.Science.Astronomy.Solar.Pipeline

/-! # Error propagation for the low-order solar position profile -/

public noncomputable section

namespace Silmaril.Science.Astronomy.Solar

/-! ## Orbit and aberration -/

/-- The low-order eccentricity stays in the interval used by the radius estimate. -/
theorem eccentricity_bounds (tt : Epoch .tt) (ht : |ttCenturies tt| ≤ 2) :
    0 ≤ eccentricity tt ∧ eccentricity tt ≤ 0.017 :=
  Proofs.Science.Astronomy.Solar.eccentricity_bounds tt ht

/-- The profile has a positive radius on two TT centuries on either side of J2000. -/
theorem lowOrderOrbit_radius_bounds (tt : Epoch .tt) (ht : |ttCenturies tt| ≤ 2) :
    0.98 ≤ (lowOrderOrbit tt).radiusAU ∧ (lowOrderOrbit tt).radiusAU ≤ 1.02 :=
  Proofs.Science.Astronomy.Solar.lowOrderOrbit_radius_bounds tt ht

/-- At positive distance the annual correction is westward. -/
theorem annualAberration_nonpositive (radiusAU : ℝ) (h : 0 < radiusAU) :
    annualAberration radiusAU ≤ 0 :=
  Proofs.Science.Astronomy.Solar.annualAberration_nonpositive radiusAU h

/-- Positive radii sharing a lower bound give an explicit inverse-distance estimate. -/
theorem annualAberration_bound {r s m : ℝ} (hm : 0 < m) (hr : m ≤ r) (hs : m ≤ s) :
    |annualAberration r - annualAberration s| ≤ aberrationAtOneAU * |r - s| / m ^ 2 :=
  Proofs.Science.Astronomy.Solar.annualAberration_bound hm hr hs

/-- Longitude error splits into geometric longitude and distance contributions. -/
theorem correctedLongitude_bound (p q : Orbit) {m : ℝ}
    (hm : 0 < m) (hp : m ≤ p.radiusAU) (hq : m ≤ q.radiusAU) :
    circularDistance p.correctedLongitude q.correctedLongitude ≤
      circularDistance p.geometricLongitudeRadians q.geometricLongitudeRadians +
        aberrationAtOneAU * |p.radiusAU - q.radiusAU| / m ^ 2 :=
  Proofs.Science.Astronomy.Solar.correctedLongitude_bound p q hm hp hq

/-! ## Circular and vector propagation -/

/-- Whole turns preserve the angular chord. -/
theorem circularDistance_fullTurn (a b : ℝ) (k : ℤ) :
    circularDistance (a + k * (2 * Real.pi)) b = circularDistance a b :=
  Proofs.Science.Astronomy.Solar.circularDistance_fullTurn a b k

/-- Any pair of real representatives bounds the angular chord. -/
theorem circularDistance_le_abs (a b : ℝ) :
    circularDistance a b ≤ |a - b| :=
  Proofs.Science.Astronomy.Solar.circularDistance_le_abs a b

/-- The angular chord for a sum is bounded by the two component chords. -/
theorem circularDistance_add (a b c d : ℝ) :
    circularDistance (a + b) (c + d) ≤ circularDistance a c + circularDistance b d :=
  Proofs.Science.Astronomy.Solar.circularDistance_add a b c d

/-- Separate UT1-day error, TT precession error and east longitude error. -/
theorem localSidereal_bound (tt tt' : Epoch .tt) (ut1 ut1' : Epoch .ut1) (lon lon' : ℝ) :
    circularDistance (localSidereal tt ut1 lon) (localSidereal tt' ut1' lon') ≤
      (2 * Real.pi * 1.00273781191135448) * |ut1.days - ut1'.days| +
        circularDistance (siderealPrecession tt) (siderealPrecession tt') +
        circularDistance lon lon' :=
  Proofs.Science.Astronomy.Solar.localSidereal_bound tt tt' ut1 ut1' lon lon'

/-- On the ecliptic the angular chord equals the Cartesian direction error. -/
theorem eclipticDirection_distance (a b : ℝ) :
    ‖eclipticDirection a - eclipticDirection b‖ = circularDistance a b :=
  Proofs.Science.Astronomy.Solar.eclipticDirection_distance a b

/-- The ecliptic direction is a unit ray. -/
theorem eclipticDirection_unit (a : ℝ) : ‖eclipticDirection a‖ = 1 :=
  Proofs.Science.Astronomy.Solar.eclipticDirection_unit a

/-- The obliquity rotation preserves Euclidean length. -/
theorem equatorialDirection_norm (a : ℝ) (v : Vec3) :
    ‖equatorialDirection a v‖ = ‖v‖ :=
  Proofs.Science.Astronomy.Solar.equatorialDirection_norm a v

/-- The rotation to the sidereal meridian preserves Euclidean length. -/
theorem meridianDirection_norm (a : ℝ) (v : Vec3) :
    ‖meridianDirection a v‖ = ‖v‖ :=
  Proofs.Science.Astronomy.Solar.meridianDirection_norm a v

/-- The rotation to east, north and up preserves Euclidean length. -/
theorem horizonDirection_norm (a : ℝ) (v : Vec3) :
    ‖horizonDirection a v‖ = ‖v‖ :=
  Proofs.Science.Astronomy.Solar.horizonDirection_norm a v

/-- Obliquity error contributes an angle chord times the reference ray length. -/
theorem equatorialDirection_bound (a b : ℝ) (v w : Vec3) :
    ‖equatorialDirection a v - equatorialDirection b w‖ ≤
      ‖v - w‖ + circularDistance a b * ‖w‖ :=
  Proofs.Science.Astronomy.Solar.equatorialDirection_bound a b v w

/-- Sidereal angle error contributes an angle chord times the reference ray length. -/
theorem meridianDirection_bound (a b : ℝ) (v w : Vec3) :
    ‖meridianDirection a v - meridianDirection b w‖ ≤
      ‖v - w‖ + circularDistance a b * ‖w‖ :=
  Proofs.Science.Astronomy.Solar.meridianDirection_bound a b v w

/-- Latitude error contributes an angle chord times the reference ray length. -/
theorem horizonDirection_bound (a b : ℝ) (v w : Vec3) :
    ‖horizonDirection a v - horizonDirection b w‖ ≤
      ‖v - w‖ + circularDistance a b * ‖w‖ :=
  Proofs.Science.Astronomy.Solar.horizonDirection_bound a b v w

/-- All three directions in the assembled profile are unit rays. -/
theorem position_unit (tt : Epoch .tt) (ut1 : Epoch .ut1) (site : Site) :
    ‖(position tt ut1 site).ecliptic‖ = 1 ∧
      ‖(position tt ut1 site).equatorial‖ = 1 ∧ ‖(position tt ut1 site).horizontal‖ = 1 :=
  Proofs.Science.Astronomy.Solar.position_unit tt ut1 site

/-- Propagate geometric orbit, radius, obliquity, sidereal angle and latitude to the local ray. -/
theorem position_horizontal_bound (tt tt' : Epoch .tt) (ut1 ut1' : Epoch .ut1) (site site' : Site)
    (ht : |ttCenturies tt| ≤ 2) (ht' : |ttCenturies tt'| ≤ 2) :
    ‖(position tt ut1 site).horizontal - (position tt' ut1' site').horizontal‖ ≤
      circularDistance (lowOrderOrbit tt).geometricLongitudeRadians
          (lowOrderOrbit tt').geometricLongitudeRadians +
        aberrationAtOneAU * |(lowOrderOrbit tt).radiusAU - (lowOrderOrbit tt').radiusAU| / (0.98 : ℝ) ^ 2 +
        circularDistance (meanObliquity tt) (meanObliquity tt') +
        circularDistance (localSidereal tt ut1 site.eastLongitudeRadians)
          (localSidereal tt' ut1' site'.eastLongitudeRadians) +
        circularDistance site.latitudeRadians site'.latitudeRadians :=
  Proofs.Science.Astronomy.Solar.position_horizontal_bound tt tt' ut1 ut1' site site' ht ht'

/-! ## Angle guards and propagation -/

/-- A phase exists exactly when its complex projection is nonzero. -/
theorem phase_defined_iff (z : ℂ) : (phase z).isSome = true ↔ z ≠ 0 :=
  Proofs.Science.Astronomy.Solar.phase_defined_iff z

/-- Right ascension requires a nonzero equatorial projection. -/
theorem rightAscension_defined_iff (v : Vec3) :
    (rightAscension v).isSome = true ↔ xy v ≠ 0 :=
  Proofs.Science.Astronomy.Solar.rightAscension_defined_iff v

/-- Hour angle uses the same projection guard as right ascension. -/
theorem hourAngle_defined_iff (a : ℝ) (v : Vec3) :
    (hourAngle a v).isSome = true ↔ xy v ≠ 0 :=
  Proofs.Science.Astronomy.Solar.hourAngle_defined_iff a v

/-- Azimuth is undefined when the east and north coordinates both vanish. -/
theorem azimuth_defined_iff (v : Vec3) :
    (azimuth v).isSome = true ↔ ¬ (v 1 = 0 ∧ v 0 = 0) :=
  Proofs.Science.Astronomy.Solar.azimuth_defined_iff v

/-- The elevation plane preserves the ray length, including for polar rays. -/
theorem elevationPlane_norm (v : Vec3) : ‖elevationPlane v‖ = ‖v‖ :=
  Proofs.Science.Astronomy.Solar.elevationPlane_norm v

/-- A nonzero ray suffices to define declination. -/
theorem declination_defined_iff (v : Vec3) :
    (declination v).isSome = true ↔ v ≠ 0 :=
  Proofs.Science.Astronomy.Solar.declination_defined_iff v

/-- A nonzero ray suffices to define altitude. -/
theorem altitude_defined_iff (v : Vec3) :
    (altitude v).isSome = true ↔ v ≠ 0 :=
  Proofs.Science.Astronomy.Solar.altitude_defined_iff v

/-- The low-order equatorial projection is bounded below by the absolute cosine of obliquity. -/
theorem equatorialProjection_ge_abs_cos (eclLon obliquity : ℝ) :
    |Real.cos obliquity| ≤ ‖xy (equatorialDirection obliquity (eclipticDirection eclLon))‖ :=
  Proofs.Science.Astronomy.Solar.equatorialProjection_ge_abs_cos eclLon obliquity

/-- The hour angle represents local sidereal angle minus right ascension on the circle. -/
theorem hourAngle_phase (a : ℝ) (v : Vec3) :
    (hourAngle a v).map unitCircle = (rightAscension v).map (fun ra => unitCircle (a - ra)) :=
  Proofs.Science.Astronomy.Solar.hourAngle_phase a v

/-- Right ascension propagates under a positive equatorial projection guard. -/
theorem rightAscension_bound (v w : Vec3) {m : ℝ}
    (hm : 0 < m) (hv : m ≤ ‖xy v‖) (hw : m ≤ ‖xy w‖) :
    ∃ a b, rightAscension v = some a ∧ rightAscension w = some b ∧
      circularDistance a b ≤ 2 * ‖v - w‖ / m :=
  Proofs.Science.Astronomy.Solar.rightAscension_bound v w hm hv hw

/-- Hour-angle error adds the sidereal chord to the guarded right-ascension bound. -/
theorem hourAngle_bound (a b : ℝ) (v w : Vec3) {m : ℝ}
    (hm : 0 < m) (hv : m ≤ ‖xy v‖) (hw : m ≤ ‖xy w‖) :
    ∃ h k, hourAngle a v = some h ∧ hourAngle b w = some k ∧
      circularDistance h k ≤ circularDistance a b + 2 * ‖v - w‖ / m :=
  Proofs.Science.Astronomy.Solar.hourAngle_bound a b v w hm hv hw

/-- Azimuth propagates under a positive horizontal projection guard. -/
theorem azimuth_bound (v w : Vec3) {m : ℝ}
    (hm : 0 < m) (hv : m ≤ ‖xy v‖) (hw : m ≤ ‖xy w‖) :
    ∃ a b, azimuth v = some a ∧ azimuth w = some b ∧
      circularDistance a b ≤ 2 * ‖v - w‖ / m :=
  Proofs.Science.Astronomy.Solar.azimuth_bound v w hm hv hw

/-- Declination uses a lower bound on the full ray norm. -/
theorem declination_bound (v w : Vec3) {m : ℝ}
    (hm : 0 < m) (hv : m ≤ ‖v‖) (hw : m ≤ ‖w‖) :
    ∃ a b, declination v = some a ∧ declination w = some b ∧
      circularDistance a b ≤ 2 * ‖v - w‖ / m :=
  Proofs.Science.Astronomy.Solar.declination_bound v w hm hv hw

/-- Altitude uses a lower bound on the full ray norm. -/
theorem altitude_bound (v w : Vec3) {m : ℝ}
    (hm : 0 < m) (hv : m ≤ ‖v‖) (hw : m ≤ ‖w‖) :
    ∃ a b, altitude v = some a ∧ altitude w = some b ∧
      circularDistance a b ≤ 2 * ‖v - w‖ / m :=
  Proofs.Science.Astronomy.Solar.altitude_bound v w hm hv hw

end Silmaril.Science.Astronomy.Solar
