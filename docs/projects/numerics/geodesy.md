# Civil geodesy foundations

Import `Silmaril.Science.Geodesy.Defs` for the coordinate and datum types, and
`Silmaril.Science.Geodesy.Thms` for their laws. Both use the namespace
`Silmaril.Science.Geodesy`. The code uses exact real numbers with lengths in
metres and angles in radians.

- `Latitude` has separate geodetic, geocentric and authalic indices and an
  inclusive range of `[-π/2, π/2]`. Geodetic angles use the ellipsoid's
  outward normal, geocentric angles use the direction from the centre, and
  authalic latitude is the equal-area spherical convention. This API consumes
  geodetic latitude and provides the other indices for callers to distinguish
  auxiliary coordinates. Conversion between latitude conventions is outside
  the API.
- `Longitude.normalize` selects the east-positive representative in
  `(-π, π]`. Equality of normalized values is equivalent to a difference of
  an integer multiple of `2π`. Both signs of π normalize to π.
  `GeodeticLocation.Equivalent` identifies all longitudes at either pole
  separately. The forward maps respect this equivalence, as must a supplied
  `Geoid` field.
- `Sphere` takes a positive radius. `Ellipsoid` takes an equatorial semiaxis
  `a` and polar semiaxis `b` satisfying `0 < b ≤ a`.
  `GeodeticDatum` supplies the reference ellipsoid, datum identity and
  realization. `VerticalDatum` supplies the orthometric datum identity and
  realization paired with that geodetic datum. A `Geoid` supplies signed
  undulation values for that pair.
- `EllipsoidalHeight`, `OrthometricHeight` and `Undulation` distinguish
  the three metre quantities and their datum indices. The modeled relation
  at a location is exactly `h = H + N`. If an ellipsoidal height is formed
  from an orthometric height using a reference undulation, recovering the
  orthometric height using a supplied undulation gives absolute residual
  `|N_supplied - N_reference|`. The bound assumes a bound on this error
  for the same location and datum pair. Physical relation error, datum
  realization accuracy and grid interpolation error require separate inputs.

## Forward Cartesian map and comparison

`Ellipsoid.toBodyFixed` puts the origin at the ellipsoid centre, x at the
equatorial prime meridian, y at equatorial longitude π/2 and z north. For
latitude φ and longitude λ, write the unit normal as
`n = (cos φ cos λ, cos φ sin λ, sin φ)` and
`D = sqrt(a² cos² φ + b² sin² φ)`. The forward map returns
`(a² nₓ / D, a² nᵧ / D, b² n_z / D) + h n`. The surface theorem verifies
the ellipsoid equation and the normal theorem identifies half its level-set
gradient as `n / D`. The quotients are well-defined because `b ≤ D ≤ a`.

`GeodeticDatum.toCartesian` uses a datum-indexed ellipsoidal height and a
caller-supplied `CartesianFrame`. The frame maps body-fixed displacements
by a linear isometry and adds the chart position of the body centre.
`CartesianFrame.distance_ofBodyFixed` checks that the translation and
orthogonal axes preserve Euclidean distance. Use `Geometry3.toEuclidean` for
the Mathlib value. In a matching metre chart the result can populate
`Silmaril.Science.GNSS.Position.meters`. An adapter to
`Silmaril.Logic.Ephemeris` must match its axes, chosen origin, and length unit.
The geodesy modules depend on the shared `Geometry3` and Mathlib APIs.
Earth orientation, coordinate epoch and transformations between datum
realizations are caller responsibilities.

`Ellipsoid.sameGeodeticCoordinates` returns the ellipsoid point and the point
on the equatorial-radius sphere with the same geodetic angles and signed
normal offset, in a common centre and axes.
`Ellipsoid.sameGeodeticCoordinates_distance_le` bounds their Euclidean chord
displacement by `2(a - b)` metres uniformly over all these inputs. The common
offset cancels, including at the antimeridian and poles. This is a
point-displacement bound for this correspondence. Surface geodesic distances
and authalic correspondences are outside its scope.

The forward map is defined for every real height. Pole longitudes are
indeterminate, and sufficiently negative offsets can give coincident
Cartesian points. The inverse laws cover height on the equatorial prime
meridian branch `h > -a`, which maps bijectively to the positive body-fixed
x half-axis via `x = a + h`. General Cartesian-to-geodetic inversion and
numerical error guarantees for named ellipsoids or geoid grids are outside
this API.

## Verification

```sh
lake build --wfail +Silmaril.Science.Geodesy.Thms +Silmaril.Science.Geodesy.Tests
scripts/check-layout.sh
```

Lake's existing `Silmaril.Science.+` and `Silmaril.Proofs.Science.+` globs
discover the modules. The tests use synthetic data for the seam, poles,
equatorial branch, spherical limit and height conversion.

## Pinned references

- IOGP, *Coordinate Conversions and Transformations including Formulas*,
  Guidance Note 7 part 2, publication 373-7-2, September 2019.
  Sections 1.1, 1.3–1.4 and 4.1.1 give the semiaxes and angular conventions and
  the forward equations for EPSG method 9602. The implementation writes the
  prime vertical radius as `a² / D`. PDF SHA-256
  `8951d9641e6a65a071e865d1e6bb0611d0d7248772fa3054496fc14041183465`.
  [IOGP PDF](https://www.iogp.org/wp-content/uploads/2019/09/373-07-02.pdf)
- John P. Snyder, *Map Projections: A Working Manual*, USGS Professional
  Paper 1395, 1987, “Auxiliary Latitudes,” pp. 13–16. The section defines
  geodetic, geocentric and authalic latitude. PDF SHA-256
  `8c4a1f30dd9202816f2717ea97e5fb6d412263f0ee6c40ed6ce8a55918cff078`.
  [USGS PDF](https://pubs.usgs.gov/pp/1395/report.pdf)
- David B. Zilkoski, Edward E. Carlson and Curtis L. Smith, *Guidelines for
  Establishing GPS-Derived Orthometric Heights*, NOAA Technical Memorandum
  NOS NGS 59, 26 March 2008, pp. 2–3, eq. (1) and fig. 1. This reference
  gives the height definitions and approximate physical relation modeled
  here by an exact algebraic identity. PDF SHA-256
  `aa048b2df93d4ea9ae5e76da2c88e21e95973bf7072d23ee31864c5f78d2157f`.
  [NOAA PDF](https://geodesy.noaa.gov/PUBS_LIB/NGS592008069FINAL2.pdf)
