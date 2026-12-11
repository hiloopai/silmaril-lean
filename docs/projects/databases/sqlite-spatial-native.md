# Native SQLite spatial conformance

The [fixture](../../../tools/sqlite-spatial-native/check.py) compiles the SQLite
3.54.1 release amalgamation into a fresh native shared library for each
profile. It opens an in-memory database in each library through SQLite's C
API. The SQL observations are checked against the [fixture
expectations](../../../tools/sqlite-spatial-native/cases.py) before a JSON report
is printed. Compilation, identity, SQL, and expectation failures exit
nonzero.

## Replay

Use Python 3 with its standard library, a native GCC or Clang toolchain, and
the usual Linux system libraries. The recorded runs use Debian 13 on
x86-64, GCC 14.2.0 and Clang 19.1.7, with `-std=gnu11 -O2
-ffp-contract=off -fPIC -shared` and `-lm -ldl -pthread`. Each invocation
creates and cleans up its own temporary directory.

```sh
python3 -B tools/sqlite-spatial-native/check.py > spatial-gcc.json
CC=clang python3 -B tools/sqlite-spatial-native/check.py \
  --archive /path/to/sqlite-amalgamation-3540100.zip > spatial-clang.json
```

The first command downloads the release over HTTPS. The local override
works offline and uses the same hash checks. The runner extracts and
compiles only `sqlite3.c`. It checks the exact version and source ID through
both the C API and SQL in every successful build. [Release
archive][archive] · [SQLite download page][download] · [SQLite 3.54.1
release notes][release]

| Artifact | Digest |
| --- | --- |
| Release ZIP, SHA-256 | `0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9` |
| Release ZIP, SHA3-256 published by SQLite | `92281c86e2957f9b9305890f9ac04204caa7b677cc868dc326d942689df28e30` |
| `sqlite3.c`, SHA-256 | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |
| `sqlite3.c`, SHA3-256 published by SQLite | `e2b869d3003b33c942b7dd7063604fbc53553e1b66609570df39b9b7b558ee81` |
| Raw Fossil manifest, SHA3-256 | `555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76` |

The SQLite Git tag `version-3.54.1` resolves to
`57520227c95396ce39ba6ecaac8d475b78dd3964`. Its `manifest.uuid` matches the
SHA3-256 of the raw Fossil manifest. The runtime source ID prefixes that
digest with `2026-10-16 14:45:20`. The two source files below also hash to
their corresponding entries in the manifest. These links support inspection
of the source profile alongside the amalgamation replay. [Git
tag][tag] · [Git manifest UUID][uuid] · [Raw Fossil manifest][manifest]

| Source file | SHA3-256 |
| --- | --- |
| [`ext/rtree/rtree.c`][rtree-source] | `b8b0da37575926570672d163b8ce6f4556e51cdcd0ce072d0e70a0711b57258a` |
| [`ext/rtree/geopoly.c`][geopoly-source] | `5d8bdbd239c806bd71de10b4aacd351309550719bb2776f80239ddb962b175d7` |

## Build and registration profiles

Every row compiled on both tested toolchains. The runner checks the spatial
entries in `PRAGMA compile_options`, module names in `pragma_module_list`,
and function names and arities in `pragma_function_list`. It also creates
and uses the available virtual tables and checks SQL errors for absent
modules and representative scalars. The flag names below omit the common
`SQLITE_` prefix.

| Flags | R*Tree SQL modules and helpers | Geopoly SQL module and functions |
| --- | --- | --- |
| None | Absent | Absent |
| `ENABLE_RTREE` | `rtree` real, `rtree_i32` integer | Absent |
| `ENABLE_RTREE`, `ENABLE_GEOPOLY` | `rtree` real, `rtree_i32` integer | Present |
| `ENABLE_RTREE`, `RTREE_INT_ONLY` | Both integer | Absent |
| `ENABLE_GEOPOLY` | Absent | Absent |
| `ENABLE_GEOPOLY`, `RTREE_INT_ONLY` | Absent | Absent |
| `ENABLE_RTREE`, `ENABLE_GEOPOLY`, `RTREE_INT_ONLY` | Both integer | Present, with integer index bounds |

Geopoly alone is unsupported as a way to enable the SQL extension in this
amalgamation. The compile option is reported. The core invokes
`sqlite3RtreeInit` only with R*Tree enabled. That initializer registers
Geopoly when its flag is also defined. Upstream calls `SQLITE_RTREE_INT_ONLY`
deprecated and untested. The mixed build is included as a pinned
characterization. [Core initializer][core-init] · [R*Tree
registration][registration] · [Compile options][int-only]

## R*Tree boxes

The reference uses exact endpoint values for two-axis closed boxes.
Intersection is nonempty when the greater lower bound is at most the lesser
upper bound on each axis. Contained-within requires both endpoints on each
axis to lie in the query window. The fixture specifies the expected stored
endpoints independently and checks native row IDs against the reference on
those endpoints. The report includes the exact-input row IDs for the same
queries.

- The ordinary `rtree` exposes SQL `real` coordinates. It stores the point
  box at `16777217` with x bounds `[16777216,16777218]` and the one at
  `-16777217` with x bounds `[-16777218,-16777216]`. The original positive
  point still hits with inclusive overlap. The point at `16777216` gives a
  false-positive overlap, and the original point window gives a
  false-negative contained-within result. Enlarging the window to the
  stored endpoints recovers that hit.
- Both modules include a shared corner and a degenerate point box in a
  boundary query. A gap on the other axis excludes both. `rtree_i32`
  preserves each in-range integer, including both signed-32 limits, and
  exposes SQL `integer` coordinates. Inserting one step beyond either
  limit clamps to that limit. A query at the original outside coordinate
  still misses those rows.
- In floating-enabled builds, the query at `16777217.5` overlaps the
  widened real box and misses the exact integer box. The real box fails
  contained-within when the lower query bound is `16777216.5`. These
  inclusive comparisons retain binary64 query constants between stored
  binary32 endpoints. With `RTREE_INT_ONLY`, both table names store exact
  coordinates on the signed-32 domain and convert fractional query
  parameters to signed-64 integers. The same overlap query then hits the
  stored integer point at `16777217`.

The source uses `rtreeValueDown` and `rtreeValueUp` for outward binary32
bounds, `rtreeValueInt32` for clamped integer input, and `RtreeDValue` for
leaf comparisons. The planner can omit the SQL recheck for inclusive
endpoint constraints, so the pushed-down integer comparison is visible
with the fractional RHS in the integer-only build. [Float
conversion][float-write] · [Integer conversion][int-write] · [Comparison
types][value-types] · [Leaf comparisons][leaf] · [Query parameter
conversion][rhs] · [Constraint omission][omit]

The observations correlate with the closed-box and snapshot theorems in
[#5610][rtree-pr]. Those Lean results prove the endpoint-predicate
equivalence on supplied coordinates, overlap completeness and
contained-within soundness under enclosure, and exactness within the
checked signed-32 domain. The native fixture supplies particular stored
values and reproduces the two reverse-direction counterexamples. SQLite's
conversion, clamping, fractional RHS coercion, and planner behavior are
source and runtime observations. The replay runs independently of the Lean
model. [Lean theorem header][rtree-thms] · [Lean cases][rtree-tests]

## Geopoly relations and source profile

The inputs are simple planar polygons with independently evident relations.
The two disjoint triangles with overlapping boxes lie in `x+y <= 4` and
`x+y >= 5` respectively. Their boxes are `[0,4]²` and `[1,4]²`, so the
first box contains the second. The partial-overlap rectangles have
positive intersection area with crossing edges and no coincident segments.
Both argument orders are checked. [Geopoly SQL
documentation][geopoly-doc] · [Pinned SQL implementation][overlap-codes]

| Geometry of A and B | `overlap(A,B)` | `overlap(B,A)` | `within(A,B)` | `within(B,A)` |
| --- | ---: | ---: | ---: | ---: |
| Disjoint, including overlapping bounding boxes | 0 | 0 | 0 | 0 |
| Edge-only contact, vertical or sloped | 0 | 0 | 0 | 0 |
| Vertex-only contact | 0 | 0 | 0 | 0 |
| Partial area overlap | 1 | 1 | 0 | 0 |
| Equal, rotating the starting vertex | 4 | 4 | 2 | 2 |
| A strictly contains B | 3 | 2 | 0 | 1 |
| A contains B with a shared edge segment | 3 | 2 | 0 | 1 |
| Same triangular region, B subdivides a sloped edge | 3 | 1 | 0 | 0 |

For the tested edge and vertex contacts, closed polygons share points
while `geopoly_overlap` returns zero. For strict containment,
`geopoly_within(A,B)` returns 1 when **A is inside B**, as implemented by
mapping overlap code 2 to 1. The comment above the pinned C function
describes the opposite direction. In the subdivision case, inserting
`(3,1)` into the edge from `(0,0)` to `(9,3)` leaves the region and its
area of 27 unchanged. The native sweep produces different codes in the
two argument orders. The subdivision changes its finite-precision slope
and intercept calculations. [Spatial interface survey](sqlite-spatial.md#geopoly-interface) ·
[Segment arithmetic][segments] · [Sweep implementation][sweep] ·
[Within implementation][within]

The virtual-table probes use `geopoly_overlap(_shape, ?)` and
`geopoly_within(_shape, ?)` and check the returned row IDs. A bare overlap
predicate with a NULL query shape returns `SQLITE_ERROR` on the indexed
path. Evaluating `geopoly_overlap(_shape,NULL)<>0` as a scalar filter
returns an empty result. [Virtual-table filter][filter]

`geopoly_contains_point` returns 2 inside, 1 on an edge or vertex, and 0
outside. The 4-by-4 square has signed area 16 counterclockwise and −16
clockwise. `geopoly_ccw` restores positive area and yields an equal
polygon. Polygon vertices are binary32. Moving the left edge of a
width-three rectangle from `16777217` to `16777216` during parsing changes
its area from the exact input's 12 to 16 and makes `(16777216,2)` a boundary
point. [Point codes][point] · [Area and
orientation][area] · [Coordinate type][coordinates]

The tested scalar calls return SQL NULL for a NULL polygon or the ordinary
text `not a polygon`, including either argument of the two-polygon
predicates. For a valid polygon, the tested NULL or nonnumeric text point
coordinate is read as zero. The table rejects the NULL shape with
`SQLITE_ERROR`. It accepts that particular text as a text row with NULL
scalar area. The parser leaves the status at `SQLITE_OK` for this input
while returning no polygon. The table path checks the status and keeps the
original value. The row is absent from both predicate results. [Parser and
argument decoding][parse] · [Table update][update]

In the mixed build, `RtreeCoord.f` has integer type through `RtreeValue`.
Geopoly uses binary32 for its polygon payload. A rectangle with
bounds `[-0.75,-0.25] × [0.25,0.75]` has an all-zero index box in that build
and fractional index bounds in the ordinary build, as read through
`rtreenode`. Both return the same row with area `0.25` in the tested
self-overlap query. The Geopoly evidence covers the supplied shapes and
profiles. [R*Tree union and types][value-types] · [Bounding-box
assignment][bounds]

[archive]: https://sqlite.org/2026/sqlite-amalgamation-3540100.zip
[download]: https://sqlite.org/download.html
[release]: https://sqlite.org/releaselog/3_54_1.html
[tag]: https://github.com/sqlite/sqlite/tree/version-3.54.1
[uuid]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/manifest.uuid
[manifest]: https://sqlite.org/src/raw/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76
[rtree-source]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c
[geopoly-source]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c
[core-init]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/main.c#L60-L70
[registration]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L4364-L4407
[int-only]: https://sqlite.org/compile.html#rtree_int_only
[float-write]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L3054-L3081
[int-write]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L628-L640
[value-types]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L220-L338
[leaf]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L1395-L1419
[rhs]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L1988-L2006
[omit]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L2130-L2160
[rtree-pr]: https://github.com/hiloopai/silmaril-lean/pull/5610
[rtree-thms]: ../../../Silmaril/Machine/SQLite/Spatial/RTree/Thms.lean
[rtree-tests]: ../../../Silmaril/Machine/SQLite/Spatial/RTree/Tests.lean
[geopoly-doc]: https://sqlite.org/geopoly.html#the_geopoly_overlap_p1_p2_function
[overlap-codes]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L1183-L1211
[segments]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L910-L969
[sweep]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L1070-L1180
[within]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L854-L878
[filter]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L1360-L1465
[point]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L810-L849
[area]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L483-L559
[coordinates]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L85-L96
[parse]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L221-L349
[update]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L1645-L1737
[bounds]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L634-L698
