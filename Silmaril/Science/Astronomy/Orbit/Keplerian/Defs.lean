module

public import Silmaril.Prelude.Vec3.Defs
public import Silmaril.Science.Astronomy.Foundation.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Regular elliptic osculating elements at one epoch

The chart gives the instantaneous centre-relative position and velocity of a
two-body reference ellipse. Its components are in fixed, right-handed inertial
axes with the ICRS orientation used by Astronomy.Foundation. The reference
plane is xy, its positive pole is +z, and longitude is measured from +x toward
+y. The orbital plane is inclined about the ascending node. The centre supplies
the origin only, so the axes do not rotate with it.

Use a Foundation `Epoch .tdb`, measured in days from numerical JD 2451545.0.
Lengths are in kilometres, velocity is in km/s, eccentricity is dimensionless
and angles are in radians. The caller supplies the adopted positive
gravitational parameter in km³/s². For exact relative two-body dynamics it is
G times the sum of the masses. A test-particle model
can supply the primary's GM as its own convention. Position and velocity both
refer to the same instant, centre and axes. The Foundation state describes a
barycentric state, so applying this chart to relative data requires subtracting
both barycentric positions and both barycentric velocities at the same epoch.

The forward map takes a proof of the regular elliptic domain. A circle lacks a
distinguished periapsis. Equatorial orbits in either sense lack a distinguished
ascending node. Eccentricity 1 and above is outside the elliptic domain. A
radial trajectory has zero angular momentum and no orbital plane. This interface supplies no state-to-elements inverse, ambiguity resolution,
epoch propagation or physical fit. Later charts may cover those domains and
phase conversions. Mean-element models, equinoctial conventions and TLE/SGP4
require separate profiles.

The argument of periapsis measures from the ascending node to periapsis. True
anomaly measures from periapsis to the target in the sense of motion. Longitude
of the ascending node, argument of periapsis and true anomaly may use any real
representative in radians. Whole turns leave the state invariant. The
nonperiodic inclination lies strictly between zero and π. For signed display, the
existing Foundation `wrapSigned` uses (−π, π].

## References

* [MIT 16.346, Fall 2008, Lecture 2, “Explicit Form of the Velocity Vector”
  and “Basic Two-Body Relations” (PDF pp. 2, 5)](https://ocw.mit.edu/courses/16-346-astrodynamics-fall-2008/dbce406df8d13e052f9229880ed96c02_lec_02.pdf),
  SHA-256 `5a696f60a90141aa6559c16a47e87133361523aba1aff147618ccc297753db10`.
* [NASA/JPL NAIF `oscelt_c` v1.0.3 (2021-08-10), inputs, outputs and exceptions](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/oscelt_c.html),
  SHA-256 `7488c0127840a57f2c55fa253693197ae69a71ec15dcf5ae7f3fefe4592e5cd7`.
  NAIF's interface uses periapsis distance and mean anomaly at epoch. This chart
  uses semimajor axis and true anomaly.
* [NASA/JPL SSD, Approximate Positions of the Planets, “Formulae for using the Keplerian elements”](https://ssd.jpl.nasa.gov/planets/approx_pos.html),
  SHA-256 `9f7b30ca81cc548a879565bb3f70e6899a38ff5877cb1ff16bb04892f9c4d742`.
  The displayed coordinate rotation fixes the signs of the angles. Its
  planetary fit and choice of reference plane are outside this chart.
-/

@[expose] public section

namespace Silmaril.Science.Astronomy.Orbit.Keplerian

noncomputable section

/-- The target, centre, epoch and gravity parameter for a centre-relative snapshot. -/
structure Context (BodyId : Type*) where
  target : BodyId
  centre : BodyId
  target_ne_centre : target ≠ centre
  epoch : Epoch .tdb
  mu : ℝ
  mu_pos : 0 < mu

variable {BodyId : Type*} {context : Context BodyId}

/-- Classical elements for a noncircular, nonequatorial ellipse. -/
structure Elements {BodyId : Type*} (context : Context BodyId) where
  semiMajorAxis : ℝ
  eccentricity : ℝ
  inclination : ℝ
  ascendingNode : ℝ
  argumentOfPeriapsis : ℝ
  trueAnomaly : ℝ
  semiMajorAxis_pos : 0 < semiMajorAxis
  eccentricity_range : 0 < eccentricity ∧ eccentricity < 1
  inclination_range : 0 < inclination ∧ inclination < Real.pi

/-- Position (km) and velocity (km/s) relative to the context's centre. -/
structure RelativeState {BodyId : Type*} (context : Context BodyId) where
  position : Silmaril.Vec3 ℝ
  velocity : Silmaril.Vec3 ℝ

/-- The semilatus rectum in kilometres. -/
def Elements.semilatusRectum (elements : Elements context) : ℝ :=
  elements.semiMajorAxis * (1 - elements.eccentricity ^ 2)

/-- Express orbital-plane coordinates along the ascending node and 90° ahead in the orbit. -/
def Elements.inOrbitPlane (elements : Elements context) (alongNode acrossNode : ℝ) :
    Silmaril.Vec3 ℝ :=
  let longitude := elements.ascendingNode
  let projected := acrossNode * Real.cos elements.inclination
  Silmaril.Vec3.mk
    (Real.cos longitude * alongNode - Real.sin longitude * projected)
    (Real.sin longitude * alongNode + Real.cos longitude * projected)
    (Real.sin elements.inclination * acrossNode)

/-- Rotate periapsis-aligned coordinates into the fixed axes. -/
def Elements.fromPerifocal (elements : Elements context) (x y : ℝ) : Silmaril.Vec3 ℝ :=
  let argument := elements.argumentOfPeriapsis
  elements.inOrbitPlane (Real.cos argument * x - Real.sin argument * y)
    (Real.sin argument * x + Real.cos argument * y)

/-- The positive unit normal to the orbital plane, in the fixed axes. -/
def Elements.orbitalNormal (elements : Elements context) : Silmaril.Vec3 ℝ :=
  Silmaril.Vec3.mk
    (Real.sin elements.ascendingNode * Real.sin elements.inclination)
    (-(Real.cos elements.ascendingNode * Real.sin elements.inclination))
    (Real.cos elements.inclination)

/-- Evaluate the relative state at the supplied epoch using the true anomaly there. -/
def Elements.toState (elements : Elements context) : RelativeState context :=
  let sinAnomaly := Real.sin elements.trueAnomaly
  let cosAnomaly := Real.cos elements.trueAnomaly
  let p := elements.semilatusRectum
  let radius := p / (1 + elements.eccentricity * cosAnomaly)
  let speedFactor := Real.sqrt (context.mu / p)
  { position := radius • elements.fromPerifocal cosAnomaly sinAnomaly
    velocity := speedFactor • elements.fromPerifocal (-sinAnomaly)
      (elements.eccentricity + cosAnomaly) }

end

end Silmaril.Science.Astronomy.Orbit.Keplerian
