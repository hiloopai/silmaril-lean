# Planar Geopoly semantics

The exact API covers all nondegenerate triangles over the real plane. A
triangle stores three ordered vertices whose determinant is nonzero. This
excludes repeated or collinear vertices. The affine chart maps the closed
barycentric simplex to the filled triangle. The proofs identify the strict
barycentric inequalities with the topological interior and the boundary with
both the topological frontier and the three closed segments. The exterior is
the complement of the filled triangle.

Signed area is half the determinant, positive for counterclockwise order.
Area is its absolute value. The triangular winding classification gives the
orientation sign in the interior, zero in the exterior, and no value on the
boundary. The winding definition describes triangular rings. A general ring
winding algorithm and a closed-curve index theorem remain outside this API.

[Geopoly definitions](../../Silmaril/Formats/Sqlite/Geopoly/Defs.lean) ·
[Theorems](../../Silmaril/Formats/Sqlite/Geopoly/Thms.lean)

## Bounding-box candidates

The vertex extrema give the smallest closed axis-aligned box containing the
filled triangle. A shared support point implies closed box intersection. A
shared point in both interiors implies strict overlap on both axes. Closed
support enclosure implies box enclosure, with the inner shape as the first
argument.

The Lean fixtures include edge contact, singleton vertex contact, positive
overlap, and enclosure. The triangle with vertices `(0,0), (3,0), (0,3)` and
the triangle with vertices `(3,2), (3,3), (2,3)` have boxes with strictly
overlapping interiors and have disjoint supports. The two supports satisfy
`x + y ≤ 3` and `x + y ≥ 5`, respectively. Candidate checks can therefore
produce false positives. The checks require only the exact Geopoly API.
[Checked examples](../../tests/formats/sqlite-geopoly/Geometry.lean)

## Pinned SQLite scalar results

The upstream `version-3.54.1` tag resolves to Git commit
`57520227c95396ce39ba6ecaac8d475b78dd3964`. At that commit, `VERSION` gives
`3.54.1` and `manifest.uuid` gives Fossil hash
`555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`.
The native probe requires both values via `sqlite_version()` and
`sqlite_source_id()`, and checks `ENABLE_GEOPOLY`.
[Git tag](https://github.com/sqlite/sqlite/tree/version-3.54.1) ·
[Version](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/VERSION) ·
[Fossil manifest ID](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/manifest.uuid)

| Function | Modeled result |
| --- | --- |
| `geopoly_overlap(P1,P2)` | `0` if the sweep sees no shared band, `1` on early crossing or all three bands, `2` for shared and P2-only, `3` for shared and P1-only, `4` for shared only |
| `geopoly_within(P1,P2)` | Maps overlap `2` to `1`, overlap `4` to `2`, and other integer results to `0`. P1 is the candidate inner polygon, as confirmed by the wrapper body and both argument orders in the probes. |
| `geopoly_contains_point(P,X,Y)` | `1` for a boundary hit, otherwise `2` for odd crossing parity and `0` for even parity. The Lean scan uses exact rational arithmetic and takes already converted query coordinates. |

A band here is a span with unequal ordinate values recorded by the C sweep,
with membership flags for P1-only, P2-only or both. The Lean pair wrappers
start from these flags or the early crossing or allocation-failure outcome.
A missing polygon with no reported error
yields SQL `NULL`. The wrappers preserve a reported out-of-memory error
from argument decoding or sweep allocation. For example, the blob path
explicitly reports failure to allocate the decoded polygon, whereas the JSON
parser can return a null pointer from its own allocation failure without
setting a scalar context error. Engine-level error propagation remains
outside this scalar model.
[Lean SQL model](../../Silmaril/Formats/Sqlite/Geopoly/Sql/Defs.lean) ·
[Scalar argument decoding](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L213-L348) ·
[Point and within wrappers](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L773-L880) ·
[Overlap sweep and wrapper](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L1070-L1213)

The native fixtures observed overlap `0` for edge-only and vertex-only
contact. Identical rings returned overlap `4` and within `2`, also when one
ring had a different start vertex or reversed order. A polygon inside another
with a shared edge returned overlap `2` and within `1` in the inner-first
order. The tested SQL NULL and rejected polygon values returned SQL `NULL`.
With a decoded polygon, NULL and nonnumeric point coordinates can coerce to
zero, so they can produce an integer result. The probes cover these cases,
with allocation errors modeled from the source.
[SQL probes](../../tests/formats/sqlite-geopoly/probe.sql) ·
[Expected output](../../tests/formats/sqlite-geopoly/probe.expected)

## Precision and scope

SQLite stores vertices as C `float` (`GeoCoord`) and uses a mixture of float
and double operations. The exact theories use real or rational arithmetic. In
one native fixture two distinct, properly overlapping squares with x ranges
`[16777216,16777220]` and `[16777217,16777221]` decode to the same polygon
and return overlap `4` and within `2`.
[Vertex type](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L83-L93) ·
[Sweep segment setup](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L910-L946)

Transferring a topology decision to finite precision requires explicit
margins. `Triangle.classification_stable` gives a sufficient margin for
point classification. For each of the three weights, the change must be
strictly smaller than the magnitude of the original weight. This condition
excludes points with a zero weight, including edge and vertex ties. Applying
it to a finite-precision implementation would require bounds on the weight
errors. A sweep equivalence would need separate margins for event ordering,
segment ordinates and crossing comparisons. Finite-precision error bounds,
exact-to-SQL equivalence, general simple polygons, parser and blob conformance,
aggregates, invalid-ring topology, and index execution remain outside scope.

## Reproduction

Run the scoped warning-strict Lean build, examples, and transitive axiom audit
from the repository root.

```sh
tests/formats/sqlite-geopoly/check.sh
```

To include the native probes, build the verified SQLite revision in a fresh
directory and pass the resulting shell to the same check.

```sh
set -e
repo="$PWD"
work=$(mktemp -d)
git clone --depth 1 --branch version-3.54.1 https://github.com/sqlite/sqlite.git "$work/sqlite"
test "$(git -C "$work/sqlite" rev-parse HEAD)" = 57520227c95396ce39ba6ecaac8d475b78dd3964
test "$(cat "$work/sqlite/manifest.uuid")" = 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76
mkdir "$work/build"
(cd "$work/build" && "$work/sqlite/configure" --disable-shared --enable-geopoly \
  CFLAGS='-O2 -ffp-contract=off' && make -j8 sqlite3)
"$repo/tests/formats/sqlite-geopoly/check.sh" "$work/build/sqlite3"
```
