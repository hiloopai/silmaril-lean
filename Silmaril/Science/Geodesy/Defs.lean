module

public import Silmaril.Prelude.Geometry3.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! # Civil geodetic coordinates and height datums -/

@[expose] public section

namespace Silmaril.Science.Geodesy

noncomputable section

structure Radians where
  value : ℝ

inductive LatitudeConvention where
  | geodetic
  | geocentric
  | authalic

/-- Geodetic latitude measures the surface normal, geocentric latitude measures a radial
direction, and authalic latitude denotes the latitude in an equal-area spherical convention. -/
structure Latitude (convention : LatitudeConvention) where
  angle : Radians
  inRange : angle.value ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)

/-- East-positive longitude with canonical range `(-π, π]`. -/
structure Longitude where
  angle : Radians
  inRange : angle.value ∈ Set.Ioc (-Real.pi) Real.pi

/-- The two angles differ by an integer number of full turns. -/
def Longitude.PeriodicEquivalent (x y : Radians) : Prop :=
  ∃ k : ℤ, x.value - y.value = (k : ℝ) * (2 * Real.pi)

def Longitude.normalize (angle : Radians) : Longitude :=
  ⟨⟨(angle.value : Real.Angle).toReal⟩, Real.Angle.toReal_mem_Ioc (angle.value : Real.Angle)⟩

def Longitude.primeMeridian : Longitude :=
  ⟨⟨0⟩, ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩⟩

def Latitude.equator {convention : LatitudeConvention} : Latitude convention :=
  ⟨⟨0⟩, ⟨neg_nonpos.mpr (by positivity), by positivity⟩⟩

def Latitude.northPole {convention : LatitudeConvention} : Latitude convention :=
  ⟨⟨Real.pi / 2⟩, ⟨by linarith [Real.pi_pos], le_rfl⟩⟩

def Latitude.southPole {convention : LatitudeConvention} : Latitude convention :=
  ⟨⟨-(Real.pi / 2)⟩, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩

structure GeodeticLocation where
  latitude : Latitude .geodetic
  longitude : Longitude

def GeodeticLocation.IsPole (p : GeodeticLocation) : Prop :=
  p.latitude = Latitude.northPole ∨ p.latitude = Latitude.southPole

/-- Location equality up to the arbitrary longitude at each pole. -/
def GeodeticLocation.Equivalent (p q : GeodeticLocation) : Prop :=
  p.latitude = q.latitude ∧ (p.longitude = q.longitude ∨ p.IsPole)

structure Sphere where
  radius : ℝ
  radius_pos : 0 < radius

/-- Semiaxes in metres. Equal axes give the spherical case. -/
structure Ellipsoid where
  equatorialRadius : ℝ
  polarRadius : ℝ
  polarRadius_pos : 0 < polarRadius
  polarRadius_le : polarRadius ≤ equatorialRadius

/-- Sphere whose radius is the ellipsoid's equatorial semiaxis. -/
def Ellipsoid.equatorialSphere (e : Ellipsoid) : Sphere :=
  ⟨e.equatorialRadius, e.polarRadius_pos.trans_le e.polarRadius_le⟩

/-- Identity and realization of a geodetic datum using the specified reference ellipsoid. -/
structure GeodeticDatum where
  name : String
  realization : String
  reference : Ellipsoid

/-- Identity and realization of an orthometric vertical datum paired with a geodetic datum. -/
structure VerticalDatum (datum : GeodeticDatum) where
  name : String
  realization : String

structure EllipsoidalHeight (datum : GeodeticDatum) where
  meters : ℝ

structure OrthometricHeight {datum : GeodeticDatum} (vertical : VerticalDatum datum) where
  meters : ℝ

/-- Signed separation in metres, positive when the geoid is above the reference ellipsoid. -/
structure Undulation {datum : GeodeticDatum} (vertical : VerticalDatum datum) where
  meters : ℝ

/-- A caller-supplied undulation field relative to the paired datum and reference ellipsoid.
Its values agree across equivalent geodetic locations. -/
structure Geoid {datum : GeodeticDatum} (vertical : VerticalDatum datum) where
  undulation : GeodeticLocation → Undulation vertical
  respectsLocation : ∀ {p q}, p.Equivalent q → undulation p = undulation q

/-- The modeled relation is `h = H + N` for a supplied undulation at the location. -/
def OrthometricHeight.toEllipsoidal {datum : GeodeticDatum} {vertical : VerticalDatum datum}
    (h : OrthometricHeight vertical) (n : Undulation vertical) : EllipsoidalHeight datum :=
  ⟨h.meters + n.meters⟩

def EllipsoidalHeight.toOrthometric {datum : GeodeticDatum} {vertical : VerticalDatum datum}
    (h : EllipsoidalHeight datum) (n : Undulation vertical) : OrthometricHeight vertical :=
  ⟨h.meters - n.meters⟩

/-- Unit outward normal direction specified by geodetic latitude and longitude. -/
def normalDirection (p : GeodeticLocation) : Vec3 ℝ :=
  let φ := p.latitude.angle.value
  let lon := p.longitude.angle.value
  Vec3.mk (Real.cos φ * Real.cos lon) (Real.cos φ * Real.sin lon) (Real.sin φ)

/-- The square root of the squared semiaxes weighted by the meridional normal components. -/
def Ellipsoid.normalDenominator (e : Ellipsoid) (latitude : Latitude .geodetic) : ℝ :=
  Real.sqrt ((e.equatorialRadius * Real.cos latitude.angle.value) ^ 2 +
    (e.polarRadius * Real.sin latitude.angle.value) ^ 2)

/-- The surface point with the supplied normal. Body-fixed x crosses the equator at the
prime meridian, y at longitude π/2, and z points north. The origin is the ellipsoid centre. -/
def Ellipsoid.surfaceBodyFixed (e : Ellipsoid) (p : GeodeticLocation) : Geometry3.Point :=
  let n := normalDirection p
  let d := e.normalDenominator p.latitude
  Vec3.mk (e.equatorialRadius ^ 2 * n.x / d) (e.equatorialRadius ^ 2 * n.y / d)
    (e.polarRadius ^ 2 * n.z / d)

/-- Extend a body-fixed surface point by a signed offset in metres along the normal.
All offsets have a forward value. Very negative offsets can cause coincidences. -/
def Ellipsoid.toBodyFixed (e : Ellipsoid) (p : GeodeticLocation) (offsetMeters : ℝ) :
    Geometry3.Point :=
  e.surfaceBodyFixed p + offsetMeters • normalDirection p

/-- Match numerical geodetic latitude, longitude and normal offset on the sphere. -/
def Sphere.toBodyFixed (s : Sphere) (p : GeodeticLocation) (offsetMeters : ℝ) :
    Geometry3.Point :=
  (s.radius + offsetMeters) • normalDirection p

/-- Common geodetic inputs on the reference ellipsoid and its equatorial-radius sphere.
The two points use the same body-fixed axes and centre. -/
def Ellipsoid.sameGeodeticCoordinates (e : Ellipsoid) (p : GeodeticLocation)
    (offsetMeters : ℝ) : Geometry3.Point × Geometry3.Point :=
  (e.toBodyFixed p offsetMeters, e.equatorialSphere.toBodyFixed p offsetMeters)

/-- An orthonormal Cartesian chart of the body's coordinates. `axes` maps body-fixed
displacements into chart displacements. `origin` is the chart position of the body centre. -/
structure CartesianFrame where
  axes : Geometry3.Euclidean3 ≃ₗᵢ[ℝ] Geometry3.Euclidean3
  origin : Geometry3.Point

def CartesianFrame.ofBodyFixed (frame : CartesianFrame) (p : Geometry3.Point) :
    Geometry3.Point :=
  Geometry3.transform frame.axes p + frame.origin

/-- Express a datum-indexed ellipsoidal height and geodetic location in the supplied chart. -/
def GeodeticDatum.toCartesian (datum : GeodeticDatum) (frame : CartesianFrame)
    (p : GeodeticLocation) (height : EllipsoidalHeight datum) : Geometry3.Point :=
  frame.ofBodyFixed (datum.reference.toBodyFixed p height.meters)

/-- The body-fixed positive x half-axis of the equatorial prime meridian. -/
abbrev PrimeMeridianRay := {x : ℝ // 0 < x}

/-- On the equatorial prime meridian and for offsets above `-a`, the x coordinate is `a + h`. -/
def Ellipsoid.primeMeridianRay (e : Ellipsoid) (offsetMeters : ℝ)
    (h : -e.equatorialRadius < offsetMeters) : PrimeMeridianRay :=
  ⟨e.equatorialRadius + offsetMeters, by linarith⟩

/-- Recover the height on the specified equatorial branch from its positive x coordinate. -/
def Ellipsoid.heightOnPrimeMeridianRay (e : Ellipsoid) (x : PrimeMeridianRay) : ℝ :=
  x.val - e.equatorialRadius

end

end Silmaril.Science.Geodesy
