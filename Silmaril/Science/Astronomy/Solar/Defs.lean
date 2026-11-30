module

public import Silmaril.Science.Astronomy.Foundation.Defs

/-!
# Low-order solar position

The orbit is geocentric, in the mean ecliptic and equinox of date. Annual aberration
shifts the solar centre westward before the rotation to the mean equator and equinox
of date. The horizon uses a geocentric ray in local east, north, up axes.
-/

@[expose] public noncomputable section

namespace Silmaril.Science.Astronomy.Solar

open scoped ComplexConjugate

/-- Convert degrees to radians at the source-coefficient boundary. -/
def degrees (x : ℝ) : ℝ := x * Real.pi / 180

/-- Polynomial arguments are TT Julian centuries of 36 525 days. -/
def ttCenturies (tt : Epoch .tt) : ℝ := tt.days / 36525

/-- NOAA's geometric mean solar longitude, geometric anomaly and equation of centre.
The longitude is unwrapped, the distance is in AU, and ecliptic latitude is zero. -/
structure Orbit where
  geometricLongitudeRadians : ℝ
  radiusAU : ℝ

/-- The NOAA low-order orbital eccentricity as a dimensionless ratio. -/
def eccentricity (tt : Epoch .tt) : ℝ :=
  let t := ttCenturies tt
  0.016708634 - t * (0.000042037 + 0.0000001267 * t)

/-- Radial distance in AU for eccentricity `e` and true anomaly in radians. -/
def orbitalRadiusAU (e trueAnomalyRadians : ℝ) : ℝ :=
  1.000001018 * (1 - e ^ 2) / (1 + e * Real.cos trueAnomalyRadians)

/-- NOAA GML `calcGeomMeanLongSun`, `calcGeomMeanAnomalySun`, `calcSunEqOfCenter`
and `calcSunRadVector`, using a TT argument and omitting longitude wrapping. -/
def lowOrderOrbit (tt : Epoch .tt) : Orbit :=
  let t := ttCenturies tt
  let meanLongitude := 280.46646 + t * (36000.76983 + 0.0003032 * t)
  let meanAnomaly := 357.52911 + t * (35999.05029 - 0.0001537 * t)
  let m := degrees meanAnomaly
  let centre :=
    (1.914602 - t * (0.004817 + 0.000014 * t)) * Real.sin m +
      (0.019993 - 0.000101 * t) * Real.sin (2 * m) +
      0.000289 * Real.sin (3 * m)
  ⟨degrees (meanLongitude + centre), orbitalRadiusAU (eccentricity tt) (degrees (meanAnomaly + centre))⟩

/-- IAU 2006 mean obliquity (ERFA `obl06`). -/
def meanObliquity (tt : Epoch .tt) : ℝ :=
  let t := ttCenturies tt
  degrees ((84381.406 + t * (-46.836769 + t * (-0.0001831 + t *
    (0.00200340 + t * (-0.000000576 - 0.0000000434 * t))))) / 3600)

/-- Unwrapped IAU 2000 Earth rotation angle (ERFA `era00`). -/
def earthRotation (ut1 : Epoch .ut1) : ℝ :=
  2 * Real.pi * (0.7790572732640 + 1.00273781191135448 * ut1.days)

/-- IAU 2006 accumulated precession in right ascension (ERFA `gmst06`). -/
def siderealPrecession (tt : Epoch .tt) : ℝ :=
  let t := ttCenturies tt
  degrees ((0.014506 + t * (4612.156534 + t * (1.3915817 + t *
    (-0.00000044 + t * (-0.000029956 - 0.0000000368 * t))))) / 3600)

/-- Local mean sidereal angle. Longitude is east-positive and in radians. -/
def localSidereal (tt : Epoch .tt) (ut1 : Epoch .ut1) (eastLongitudeRadians : ℝ) : ℝ :=
  earthRotation ut1 + siderealPrecession tt + eastLongitudeRadians

/-- Positive aberration constant, in radians at 1 AU (SPA equation 26). -/
def aberrationAtOneAU : ℝ := degrees (20.4898 / 3600)

/-- Signed annual aberration in radians. The propagation contract requires a positive radius. -/
def annualAberration (radiusAU : ℝ) : ℝ := -aberrationAtOneAU / radiusAU

/-- The only aberration application in the position pipeline. -/
def Orbit.correctedLongitude (o : Orbit) : ℝ :=
  o.geometricLongitudeRadians + annualAberration o.radiusAU

/-- Unit-circle embedding of a real angle in radians. -/
def unitCircle (a : ℝ) : ℂ := ⟨Real.cos a, Real.sin a⟩

/-- Chordal distance between angles. Values are invariant under full turns. -/
def circularDistance (a b : ℝ) : ℝ := ‖unitCircle a - unitCircle b‖

/-- Coordinates in the ecliptic plane, referenced to the mean equinox of date. -/
def eclipticDirection (longitudeRadians : ℝ) : Vec3 :=
  vec3 (Real.cos longitudeRadians) (Real.sin longitudeRadians) 0

/-- Complex projections use the first coordinate as the real part. -/
def xy (v : Vec3) : ℂ := ⟨v 0, v 1⟩

def yz (v : Vec3) : ℂ := ⟨v 1, v 2⟩

def xz (v : Vec3) : ℂ := ⟨v 0, v 2⟩

/-- Rotate about the ecliptic x axis by mean obliquity. -/
def equatorialDirection (obliquityRadians : ℝ) (v : Vec3) : Vec3 :=
  let p := unitCircle obliquityRadians * yz v
  vec3 (v 0) p.re p.im

/-- Equatorial direction in meridian coordinates (hour angle grows westward). -/
def meridianDirection (siderealRadians : ℝ) (v : Vec3) : Vec3 :=
  let p := unitCircle (-siderealRadians) * xy v
  vec3 p.re p.im (v 2)

/-- From meridian coordinates to (east, north, up), with north-positive latitude. -/
def horizonDirection (latitudeRadians : ℝ) (v : Vec3) : Vec3 :=
  let p := unitCircle (-latitudeRadians) * xz v
  vec3 (v 1) p.im p.re

/-- Quadrant-aware angle in `(-π, π]`. At the origin the angle is undefined. -/
def phase (z : ℂ) : Option ℝ := atan2? z.im z.re

/-- Right ascension, undefined when the projection on the equator vanishes. -/
def rightAscension (v : Vec3) : Option ℝ := phase (xy v)

/-- The meridian-plane coordinates whose phase is signed elevation. -/
def elevationPlane (v : Vec3) : ℂ := ⟨‖xy v‖, v 2⟩

/-- Declination, in radians, including at the celestial poles for nonzero rays. -/
def declination (v : Vec3) : Option ℝ := phase (elevationPlane v)

/-- Hour angle is the local mean sidereal angle minus right ascension, modulo one turn. -/
def hourAngle (siderealRadians : ℝ) (v : Vec3) : Option ℝ :=
  phase (unitCircle siderealRadians * conj (xy v))

/-- Geometric elevation of the nonzero local ray, in radians. -/
def altitude (enu : Vec3) : Option ℝ := phase (elevationPlane enu)

/-- Azimuth east from north, in radians. At zenith or nadir it is undefined. -/
def azimuth (enu : Vec3) : Option ℝ := phase ⟨enu 1, enu 0⟩

/-- Geometric observer coordinates. Latitude is north-positive and in `[-π/2, π/2]`. -/
structure Site where
  latitudeRadians : ℝ
  eastLongitudeRadians : ℝ

/-- The directions and Earth rotation used to obtain the reported angles. -/
structure Position where
  orbit : Orbit
  ecliptic : Vec3
  equatorial : Vec3
  localSiderealRadians : ℝ
  horizontal : Vec3

/-- Evaluate the low-order pipeline for TT and UT1 arguments for the same instant.
The caller supplies the clocks and observer latitude. -/
def position (tt : Epoch .tt) (ut1 : Epoch .ut1) (site : Site) : Position :=
  let o := lowOrderOrbit tt
  let ecl := eclipticDirection o.correctedLongitude
  let eq := equatorialDirection (meanObliquity tt) ecl
  let sid := localSidereal tt ut1 site.eastLongitudeRadians
  ⟨o, ecl, eq, sid, horizonDirection site.latitudeRadians (meridianDirection sid eq)⟩

end Silmaril.Science.Astronomy.Solar
