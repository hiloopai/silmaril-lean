module

public import Silmaril.Science.Astronomy.Foundation.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Geometric lunar phase and a low-order orbit

The three positions share one origin, frame, instant and length unit. The
geometry uses simultaneous center positions and a spherical lunar disk.
The concrete orbit uses TT and returns a geocentric vector in the mean
ecliptic and equinox of date, in kilometers.
-/

@[expose] public section

namespace Silmaril.Science.Astronomy.Lunar

open InnerProductGeometry

noncomputable section

/-- Supported axes for lunar snapshots. The ecliptic frame uses the mean
ecliptic and equinox at the snapshot instant. -/
inductive Frame where
  | icrs
  | meanEclipticOfDate

/-- Simultaneous positions in kilometers, with a common origin and axes. -/
structure Positions (frame : Frame) {scale : Scale} (epoch : Epoch scale) where
  position : Body → Vec3

variable {frame : Frame} {scale : Scale} {epoch : Epoch scale}

/-- Look up all three barycentric positions at the same TDB epoch. -/
def Positions.ofEphemeris? (ephemeris : Ephemeris) (epoch : Epoch .tdb) :
    Option (Positions .icrs epoch) := do
  let earth ← ephemeris.state? .earth epoch
  let moon ← ephemeris.state? .moon epoch
  let sun ← ephemeris.state? .sun epoch
  pure ⟨fun
    | .earth => earth.position
    | .moon => moon.position
    | .sun => sun.position⟩

/-- Build a snapshot from geocentric vectors in the indicated axes and epoch. -/
def Positions.geocentric (frame : Frame) (epoch : Epoch scale) (moon sun : Vec3) :
    Positions frame epoch :=
  ⟨fun
    | .earth => 0
    | .moon => moon
    | .sun => sun⟩

def Positions.earthToMoon (p : Positions frame epoch) : Vec3 := p.position .moon - p.position .earth

def Positions.earthToSun (p : Positions frame epoch) : Vec3 := p.position .sun - p.position .earth

def Positions.moonToEarth (p : Positions frame epoch) : Vec3 := p.position .earth - p.position .moon

def Positions.moonToSun (p : Positions frame epoch) : Vec3 := p.position .sun - p.position .moon

/-- The rays for elongation and phase exist on this domain. -/
def Positions.NonzeroRays (p : Positions frame epoch) : Prop :=
  p.earthToMoon ≠ 0 ∧ p.earthToSun ≠ 0 ∧ p.moonToSun ≠ 0

/-- Sun–Earth–Moon angle in radians. Use on `NonzeroRays`. -/
def elongation (p : Positions frame epoch) : ℝ := angle p.earthToSun p.earthToMoon

/-- Sun–Moon–Earth angle in radians. Use on `NonzeroRays`. -/
def phaseAngle (p : Positions frame epoch) : ℝ := angle p.moonToEarth p.moonToSun

/-- Lit fraction of the projected spherical disk as seen from Earth's center. -/
def illuminatedFraction (p : Positions frame epoch) : ℝ := (1 + Real.cos (phaseAngle p)) / 2

/-- Signed orientation of the projected elongation. The frame is right-handed
and `north` is a positive ecliptic pole in that frame. Positive means waxing in
the longitude convention, negative means waning, and zero is indeterminate. -/
def waxingIndicator (north : Vec3) (p : Positions frame epoch) : ℝ :=
  let s := p.earthToSun
  let m := p.earthToMoon
  north 0 * (s 1 * m 2 - s 2 * m 1) +
    north 1 * (s 2 * m 0 - s 0 * m 2) +
    north 2 * (s 0 * m 1 - s 1 * m 0)

/-- The vector error allowance for truncation and a time offset in days.
The rate bounds displacement per day in the comparison coordinates. -/
def timeError (truncation rate dayOffset : ℝ) : ℝ :=
  truncation + rate * |dayOffset|

/-- Relative ray error from absolute position allowances. The denominators
are the two reference ray lengths, required to be nonzero in the theorems. -/
def phaseRayError (reference : Positions frame epoch) (error : Body → ℝ) : ℝ :=
  (error .earth + error .moon) / ‖reference.moonToEarth‖ +
    (error .sun + error .moon) / ‖reference.moonToSun‖

/-- Lunar spherical coordinates in radians and kilometers. -/
structure EclipticCoordinates where
  longitude : ℝ
  latitude : ℝ
  distanceKm : ℝ

def EclipticCoordinates.toVector (p : EclipticCoordinates) : Vec3 :=
  vec3
    (p.distanceKm * Real.cos p.latitude * Real.cos p.longitude)
    (p.distanceKm * Real.cos p.latitude * Real.sin p.longitude)
    (p.distanceKm * Real.sin p.latitude)

/-- First six longitude/distance rows and first four latitude rows of ERFA
`moon98.c`, with its fundamental arguments and eccentricity factor. The input
is TT days from numerical JD 2451545. Longitude is left unwrapped. -/
def lowOrderCoordinates (tt : Epoch .tt) : EclipticCoordinates :=
  let radians (degrees : ℝ) : ℝ := degrees * (Real.pi / 180)
  let t := tt.days / 36525
  let meanLongitude := radians (218.31665436 + t * (481267.88123421 +
    t * (-0.0015786 + t * (1 / 538841 - t / 65194000))))
  let d := radians (297.8501921 + t * (445267.1114034 +
    t * (-0.0018819 + t * (1 / 545868 + t / 113065000))))
  let solarAnomaly := radians (357.5291092 + t * (35999.0502909 +
    t * (-0.0001536 + t / 24490000)))
  let lunarAnomaly := radians (134.9633964 + t * (477198.8675055 +
    t * (0.0087414 + t * (1 / 69699 - t / 14712000))))
  let f := radians (93.2720950 + t * (483202.0175233 +
    t * (-0.0036539 + t * (1 / 3526000 + t / 863310000))))
  let e := 1 + t * (-0.002516 - 0.0000074 * t)
  let longitude := 6.288774 * Real.sin lunarAnomaly +
    1.274027 * Real.sin (2 * d - lunarAnomaly) +
    0.658314 * Real.sin (2 * d) +
    0.213618 * Real.sin (2 * lunarAnomaly) -
    0.185116 * e * Real.sin solarAnomaly -
    0.114332 * Real.sin (2 * f)
  let latitude := 5.128122 * Real.sin f +
    0.280602 * Real.sin (lunarAnomaly + f) +
    0.277693 * Real.sin (lunarAnomaly - f) +
    0.173237 * Real.sin (2 * d - f)
  let distance := 385000.560 - 20905.355 * Real.cos lunarAnomaly -
    3699.111 * Real.cos (2 * d - lunarAnomaly) -
    2955.968 * Real.cos (2 * d) -
    569.925 * Real.cos (2 * lunarAnomaly) +
    48.888 * e * Real.cos solarAnomaly - 3.149 * Real.cos (2 * f)
  ⟨meanLongitude + radians longitude, radians latitude, distance⟩

/-- Geometric Earth-to-Moon vector in the mean ecliptic/equinox of date (km). -/
def lowOrderMoon (tt : Epoch .tt) : Vec3 :=
  (lowOrderCoordinates tt).toVector

/-- Pair the low-order geocentric Moon with a caller-supplied Earth-to-Sun vector
in mean ecliptic/equinox-of-date axes at the same instant, in kilometers. -/
def lowOrderPositions (tt : Epoch .tt) (earthToSun : Vec3) : Positions .meanEclipticOfDate tt :=
  Positions.geocentric .meanEclipticOfDate tt (lowOrderMoon tt) earthToSun

end

end Silmaril.Science.Astronomy.Lunar
