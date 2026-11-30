module

public import Silmaril.Science.Astronomy.Orbit.Keplerian.Thms
import Mathlib.Tactic.LinearCombination

/-! # Prograde modified equinoctial osculating elements

This Walker chart uses the instantaneous two-body state and true longitude.
It shares Keplerian's centre-relative context and fixed, right-handed,
ICRS-oriented axes. The TDB epoch is in days from JD 2451545.0. The origin
is the supplied centre and the caller supplies positive μ in km³/s².
The semilatus rectum and position are in km, velocity in km/s, longitude
in radians, and the eccentricity and inclination components dimensionless.

The prograde chart has its singular pole at inclination π. Finite h and k
encode the half-angle tangent and include zero inclination as h = k = 0.
Inclinations above π/2 are allowed up to the excluded pole. The
eccentricity is √(f² + g²), with f = g = 0 allowed. Values below, equal to,
and above one give elliptic, parabolic and hyperbolic reference conics.
For all three, p > 0 excludes radial trajectories and w = p/r > 0 selects
the finite positive-radius branch. w = 0 is excluded, including the open
conic's asymptotic direction. Longitude is periodic modulo 2π and can be
supplied as any real representative satisfying the radius guard.

The forward snapshot and the conversion from regular classical ellipses
are defined here. State-to-elements extraction, the opposite-pole chart,
time evolution and mean-element theories are outside this interface.

## References

* Walker, Ireland and Owens, “A Set of Modified Equinoctial Orbit Elements”,
  *Celestial Mechanics* 36 (August 1985), pp. 409–419. Eq. (2), p. 410 gives
  the chart, §3, pp. 412–413 gives the positive auxiliary factors and the
  open-conic discussion. [NASA ADS scan](https://articles.adsabs.harvard.edu/pdf/1985CeMec..36..409W),
  SHA-256 `2e3c6800e674bc4155f7bce779cd046753907ecc1eedce308b7922cc0bc9a790`.
* Walker, “Errata”, *Celestial Mechanics* 38 (April 1986), pp. 391–392.
  The erratum corrects equations (1), (5), (7), (9), (11) and appendix
  derivative relations. The chart in (2) and the auxiliary factors are
  unaffected. The corrected perturbation equations are outside this
  snapshot. [NASA ADS scan](https://articles.adsabs.harvard.edu/pdf/1986CeMec..38..391W),
  SHA-256 `e16b1e4a155218a0363b4ecf4b71824a8ba48e1856b787f056bc4c7cdff67463`.
* The Cartesian signs can also be checked against Williams,
  “Modified Equinoctial Elements” (2021-11-11), `equinoctial_to_cartesian`.
  [Technical note](https://degenerateconic.com/modified-equinoctial-elements.html),
  SHA-256 `2e9137206bb1d45495e1a2aa5737483c9467b0458d1d6401cf4cecdd4fb5d91d`.
-/

@[expose] public section

namespace Silmaril.Science.Astronomy.Orbit.ModifiedEquinoctial

noncomputable section

open Real (cos sin tan)

variable {BodyId : Type*} {context : Keplerian.Context BodyId}

/-- Walker's radial factor w = p/r. -/
def radiusDenominator (f g longitude : ℝ) : ℝ :=
  1 + f * cos longitude + g * sin longitude

/-- A prograde modified equinoctial snapshot on the physical radius branch. -/
structure Elements {BodyId : Type*} (context : Keplerian.Context BodyId) where
  p : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  k : ℝ
  longitude : ℝ
  p_pos : 0 < p
  radiusDenominator_pos : 0 < radiusDenominator f g longitude

/-- Radius in kilometres. -/
def Elements.radius (elements : Elements context) : ℝ :=
  elements.p / radiusDenominator elements.f elements.g elements.longitude

/-- Rotate equinoctial plane coordinates into the fixed axes. Walker's
auxiliary s² is 1 + h² + k². -/
def Elements.inPlane (elements : Elements context) (x y : ℝ) : Silmaril.Vec3 ℝ :=
  let h := elements.h
  let k := elements.k
  let tilt := 2 * (k * x - h * y) / (1 + h ^ 2 + k ^ 2)
  Silmaril.Vec3.mk (x - k * tilt) (y + h * tilt) (-tilt)

/-- Evaluate the centre-relative position and velocity at the supplied epoch. -/
def Elements.toState (elements : Elements context) : Keplerian.RelativeState context :=
  let c := cos elements.longitude
  let s := sin elements.longitude
  { position := elements.radius • elements.inPlane c s
    velocity := Real.sqrt (context.mu / elements.p) •
      elements.inPlane (-s - elements.g) (c + elements.f) }

/-- Shift true longitude by a whole number of turns on the same radius branch. -/
def Elements.addTurns (elements : Elements context) (turns : ℤ) : Elements context :=
  { elements with
    longitude := elements.longitude + turns * (2 * Real.pi)
    radiusDenominator_pos := by
      simpa only [radiusDenominator, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
        using elements.radiusDenominator_pos }

/-- Express the classical radius factor in equinoctial coordinates. -/
theorem radiusDenominator_fromClassical (e periapsisLongitude anomaly : ℝ) :
    radiusDenominator (e * cos periapsisLongitude) (e * sin periapsisLongitude)
      (periapsisLongitude + anomaly) = 1 + e * cos anomaly := by
  have h := Real.cos_sub (periapsisLongitude + anomaly) periapsisLongitude
  rw [add_sub_cancel_left] at h
  unfold radiusDenominator
  linear_combination -e * h

/-- On the regular elliptic domain, the classical parameters supply both guards. -/
def ofKeplerian (elements : Keplerian.Elements context) : Elements context where
  p := elements.semilatusRectum
  f := elements.eccentricity * cos (elements.ascendingNode + elements.argumentOfPeriapsis)
  g := elements.eccentricity * sin (elements.ascendingNode + elements.argumentOfPeriapsis)
  h := tan (elements.inclination / 2) * cos elements.ascendingNode
  k := tan (elements.inclination / 2) * sin elements.ascendingNode
  longitude := elements.ascendingNode + elements.argumentOfPeriapsis + elements.trueAnomaly
  p_pos := elements.semilatusRectum_pos
  radiusDenominator_pos := by
    rw [radiusDenominator_fromClassical]
    exact elements.radiusDenominator_pos

end

end Silmaril.Science.Astronomy.Orbit.ModifiedEquinoctial
