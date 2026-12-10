module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! # Spherical cylindrical projections

An input pair is `(longitude offset, latitude)` in radians. The offset is a real
lift relative to the chosen central meridian. An output pair is `(easting,
northing)` in the units of the radius. See `docs/projects/numerics/spherical-projections.md`
for the chart, distance conventions and source references.
-/

@[expose] public section

namespace Silmaril.Science.Geodesy.Projections

noncomputable section

/-- Choose the longitude offset in `[−π, π)`. The opposing meridian is assigned
to the western edge. A caller working across that seam can supply a continuous
real lift directly to the projection. -/
def longitudeOffset (centralMeridian longitude : ℝ) : ℝ :=
  toIcoMod Real.two_pi_pos (-Real.pi) (longitude - centralMeridian)

/-- Mercator has finite northing only at latitudes strictly between the poles. -/
def MercatorLatitude (latitude : ℝ) : Prop :=
  latitude ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)

/-- Lambert cylindrical equal-area admits both polar edges in lifted coordinates. -/
def LambertLatitude (latitude : ℝ) : Prop :=
  latitude ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)

/-- Spherical Mercator northing as a real formula. Interpret it as a projection
only on `MercatorLatitude` with positive radius. -/
def mercatorNorthing (radius latitude : ℝ) : ℝ :=
  radius * Real.log (Real.tan (Real.pi / 4 + latitude / 2))

/-- Spherical Mercator on a longitude lift, with the equator at true scale. -/
def mercator (radius : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (radius * p.1, mercatorNorthing radius p.2)

open Classical in
/-- Domain-checked Mercator. The check applies to the radius and latitude.
The supplied longitude lift is used as-is. -/
def mercator? (radius : ℝ) (p : ℝ × ℝ) : Option (ℝ × ℝ) :=
  if 0 < radius ∧ MercatorLatitude p.2 then some (mercator radius p) else none

/-- Spherical Lambert cylindrical equal-area with the equator as standard parallel. -/
def lambert (radius : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (radius * p.1, radius * Real.sin p.2)

open Classical in
/-- Domain-checked Lambert. At each pole, northing is independent of the lift.
Easting records the lift along the chart's polar edge. -/
def lambert? (radius : ℝ) (p : ℝ × ℝ) : Option (ℝ × ℝ) :=
  if 0 < radius ∧ LambertLatitude p.2 then some (lambert radius p) else none

/-- Mercator's linear scale relative to the sphere at an interior latitude. -/
def mercatorScale (latitude : ℝ) : ℝ :=
  (Real.cos latitude)⁻¹

/-- The spherical metric in `(dλ, dφ)` tangent coordinates at `latitude`. -/
def sphereTangentInner (radius latitude : ℝ) (u v : ℝ × ℝ) : ℝ :=
  (radius * Real.cos latitude) ^ 2 * u.1 * v.1 + radius ^ 2 * u.2 * v.2

/-- The Euclidean inner product in projected `(dx, dy)` coordinates. -/
def planeTangentInner (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- A differential diagonal in longitude/latitude and easting/northing order. -/
def cylindricalDifferential (east north : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (east • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (north • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Signed determinant in `(longitude, latitude)` and `(easting, northing)` order. -/
def coordinateJacobian (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : ℝ :=
  let u := D (1, 0)
  let v := D (0, 1)
  u.1 * v.2 - v.1 * u.2

/-- Spherical area per unit `dλ dφ` on the closed latitude strip. -/
def sphereAreaDensity (radius latitude : ℝ) : ℝ :=
  radius ^ 2 * Real.cos latitude

end

end Silmaril.Science.Geodesy.Projections
