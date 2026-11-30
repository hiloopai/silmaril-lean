# Spherical cylindrical projections

Import `Silmaril.Science.Geodesy.Projections.Thms` for the forward maps and their theorems.
The maps are noncomputable Lean specifications over exact real numbers with a
caller-supplied sphere radius `R > 0`.

## Coordinates and domain

Pass a pair `(λ, φ)` in radians, with east-positive longitude offset `λ` from
the central meridian and north-positive latitude `φ`. The result is
`(easting, northing)` in the same length units as `R`. Both maps send the
central meridian at the equator to the origin.

| Map | Easting | Northing | Latitude domain |
| --- | --- | --- | --- |
| `mercator?` | `R λ` | `R log(tan(π/4 + φ/2))` | `−π/2 < φ < π/2` |
| `lambert?` | `R λ` | `R sin φ` | `−π/2 ≤ φ ≤ π/2` |

The checked maps return `none` for an out-of-domain latitude or a nonpositive
radius. Mercator northing diverges towards the poles. Lambert uses the equator
as its standard parallel. Its polar edge has northing `±R`, with one easting
for each longitude lift of the same physical pole. The total real formulas
`mercator` and `lambert` serve as the functions differentiated in Lean.

`longitudeOffset λ₀ longitude` chooses the representative in `[−π, π)` and
sends the meridian opposite `λ₀` to `−π`. The two edges of the canonical map
meet on the sphere at that seam. Easting jumps by magnitude `2πR` when the
representative switches edges. For a continuous local path across the seam,
choose a continuous real lift and pass it directly. The derivative theorems
apply to this lifted chart.

An adapter from a geographic coordinate API supplies the reference sphere,
converts units and axis order, chooses the central meridian and longitude lift,
and passes the angular pair to the checked map. The Lean modules take these
inputs directly and import only Mathlib.

## Metric and area statements

For the spherical parametrization `R(cos φ cos λ, cos φ sin λ, sin φ)`, the
longitude and latitude tangents are orthogonal with lengths `R cos φ` and `R`
in the interior of the chart. Their product gives the area density `R² cos φ`.

- `hasFDerivAt_mercator` gives the diagonal differential with entries `R` and
  `R sec φ`. `mercator_tangent_inner` proves the map's Euclidean tangent inner
  product is `sec² φ` times the spherical tangent inner product in every
  direction. Lengths thus scale by `sec φ`, and angles are preserved on the
  sphere's tangent plane at each interior point.
- `mercatorScale_bounds` gives `1 ≤ sec φ ≤ sec φ₀` uniformly for
  `|φ| ≤ φ₀ < π/2`. `mercator_meridional_dist_le` uses this bound on the whole
  interval between any two latitudes in the band. On a fixed longitude lift,
  the planar distance `|y₂ − y₁|` is at most `sec φ₀ · R |φ₂ − φ₁|`.
- `lambert_jacobian` identifies the signed Jacobian of the actual derivative
  with `R² cos φ`. The positive interior density gives local area scale one.
  At each polar edge the latitude derivative and the area density vanish,
  as captured by `hasFDerivAt_lambert` and `lambert_pole_jacobian`.

Map distance is Euclidean distance in the projected plane. Chord distance is
Euclidean distance between the two points in ambient three-dimensional space.
Surface distance is the shortest length constrained to the sphere. At a fixed
longitude the meridian arc has length `R |φ₂ − φ₁|`. The chord in this case has
length `2R sin(|φ₂ − φ₁|/2)`. The two-point theorem uses the meridian arc.

## Web mapping profiles

EPSG:3857 uses WGS 84 ellipsoidal coordinates with EPSG method 1024. The method
evaluates the spherical formula with `R = 6378137 m`, the WGS 84 semi-major
axis. The profile fixes the central meridian and false offsets at zero. The
conformality theorem here uses the metric of a radius-`R` sphere. The EPSG
method has direction-dependent scale on the WGS 84 ellipsoid.

OGC WebMercatorQuad uses a square projected world extent with coordinates
between `−πR` and `πR` along each axis. The northing condition `|y| ≤ πR` gives
the cutoff `|φ| ≤ 2 atan(exp π) − π/2 ≈ 85.0511287798°`, inside the open
Mercator latitude domain. Profile adoption, clipping, numeric evaluation and
tile indexing belong to the caller's adapter. The theorems concern exact real
forward maps and their lifted differentials.

## References

- John P. Snyder, *Map Projections—A Working Manual*, USGS Professional Paper
  1395 (1987), DOI `10.3133/pp1395`. Mercator §7, pp. 41 and 44, equations
  (7-1)–(7-3). Cylindrical Equal-Area §10, p. 77, equations (10-1)–(10-2b).
  PDF SHA-256 `8c4a1f30dd9202816f2717ea97e5fb6d412263f0ee6c40ed6ce8a55918cff078`.
  [USGS report](https://pubs.usgs.gov/pp/1395/report.pdf)
- OGC *Two Dimensional Tile Matrix Set and Tile Set Metadata* 2.0,
  document 17-083r4, Annex D.1, Table D.1 and Notes 1–3. HTML SHA-256
  `87378ac2ed495d3aab53b70f3c40179a890eaf1e742a9c3d1ad8b7594da8dcf4`.
  [WebMercatorQuad](https://docs.ogc.org/is/17-083r4/17-083r4.html#WebMercatorQuad)
- EPSG Dataset v9.9.1, projected CRS 3857 and operation method 1024.
  XML SHA-256 `5c42bee68615c924bfc8db44abd754770349f58360bc3b9552ecd6a553317cee`
  (CRS) and `313a5dd322221d65e123e4d365f39b8d3580e270ad0e51a17e594fec53a4a9b0`
  (method). [CRS 3857](https://www.opengis.net/def/crs/EPSG/9.9.1/3857),
  [method 1024](https://www.opengis.net/def/method/EPSG/9.9.1/1024)

## Check

From the repository root, build the public headers, proofs and regression
examples with the pinned toolchain.

```sh
lake build --wfail +Silmaril.Science.Geodesy.Projections.Tests
```
