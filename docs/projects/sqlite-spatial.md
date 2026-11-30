# SQLite spatial interfaces

This inventory pins the SQLite 3.54.1 spatial source and records the SQL and C
interfaces available in different builds. The proposed Silmaril scope starts
with R*Tree boxes and selected planar Geopoly operations. This contribution
adds documentation only. The models, theorems and maintained conformance
fixtures below are proposals.

## Release and build inputs

The SQLite 3.54.1 release reports the following `SQLITE_SOURCE_ID`.

```text
2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76
```

The official Git mirror tag `version-3.54.1` resolves to
`57520227c95396ce39ba6ecaac8d475b78dd3964`. Its commit message records the
same Fossil origin. The raw Fossil manifest hashes to the Fossil check-in ID.
The source ZIP's `manifest.uuid` and `VERSION` agree, and its `manifest`
matches the raw manifest with one trailing archive annotation. The verified
source files include `rtree.c`, `geopoly.c`, both R*Tree headers, `zorder.c`,
and the registration and generation inputs. Their SHA3-256 hashes match
the manifest's file cards. Git mirror copies of `rtree.c` and `geopoly.c`
match the source ZIP byte for byte. This is also the source pin used by the datetime
inventory. [Release][release] · [Fossil check-in][fossil] ·
[Git mirror commit][mirror] · [Datetime source pin](sqlite-datetime.md#reference-pin)

The archive sizes and computed SHA3-256 hashes below match the
`PRODUCT` records on SQLite's official [download page][download].

| Artifact | Bytes | Verified SHA3-256 |
| --- | ---: | --- |
| [Canonical source ZIP](https://sqlite.org/2026/sqlite-src-3540100.zip) | 14899528 | `877c6f4996ce7adb368686bce21638de9e3d91534832ad3d9d119037d1bc22ad` |
| [Amalgamation ZIP](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip) | 2990966 | `92281c86e2957f9b9305890f9ac04204caa7b677cc868dc326d942689df28e30` |
| [Autoconf tarball](https://sqlite.org/2026/sqlite-autoconf-3540100.tar.gz) | 3332984 | `b6ced585c750916b1052667239a12c25a7ff34e7f06e1e6e01ecb0427657d9c4` |
| [Preprocessed source ZIP](https://sqlite.org/2026/sqlite-preprocessed-3540100.zip) | 3139216 | `77320e1ed40b7e655f27b97bff9010b3f159800eddfc4f28b9d96254d8a5bd17` |
| [Documentation ZIP](https://sqlite.org/2026/sqlite-doc-3540100.zip) | 11961740 | `6ea5c0eff56c7fb305ca85e820070eacd96da44ae9edfb04d4c82d909540297b` |
| [Linux x64 tools ZIP](https://sqlite.org/2026/sqlite-tools-linux-x64-3540100.zip) | 4324601 | `555635de98534d87a67ee2e6e1b0d79f494b1b33b223477d3e7a8ea0c66e416f` |

Canonical inputs are `ext/rtree/rtree.c` (SHA3-256
`b8b0da37575926570672d163b8ce6f4556e51cdcd0ce072d0e70a0711b57258a`) and
`ext/rtree/geopoly.c` (SHA3-256
`5d8bdbd239c806bd71de10b4aacd351309550719bb2776f80239ddb962b175d7`).
`rtree.h` is internal and `sqlite3rtree.h` supplies the public callback
declarations. `mksqlite3c.tcl` inlines R*Tree and its conditional Geopoly
include, and `mksqlite3h.tcl` appends the callback declarations to
`sqlite3.h`. The legacy preprocessed archive retains the two implementation
files as separate, byte-identical C files. The official amalgamation
`sqlite3.c` (SHA3-256
`e2b869d3003b33c942b7dd7063604fbc53553e1b66609570df39b9b7b558ee81`),
`sqlite3.h` and `shell.c` match the Autoconf and Silmaril corpus copies
byte for byte. The release docs ZIP supplies the R*Tree and Geopoly manuals
used for the interface descriptions below. [R*Tree source][rtree-source] ·
[Geopoly source][geopoly-source] · [C generator][c-gen] ·
[Header generator][h-gen] · [Corpus package](../../corpus/sqlite/package.toml) ·
[R*Tree manual][rtree-doc] · [Geopoly manual][geopoly-doc]

SQLite places the engine, these extension sources, the SQLite CLI and their
upstream tests in the public domain. Its source distribution also carries
separately licensed BSD-style configuration tooling, including Autosetup.
[Pinned license][license] · [SQLite copyright policy][copyright]

## Registration and distribution

| Build or distribution | Spatial availability |
| --- | --- |
| Canonical source tree | Split C sources, `ext/rtree/*.test`, `test_rtreedoc.c`, and `ext/misc/zorder.c`. The canonical build can use the amalgamation or build split objects. |
| Unconfigured amalgamation | Both implementations are present in `sqlite3.c`. For built-in R*Tree use `SQLITE_ENABLE_RTREE` with virtual-table support. Geopoly also needs `SQLITE_ENABLE_GEOPOLY`. Defining only the latter in a direct C build leaves the R*Tree initializer off. Keep floating-point support for Geopoly. Its ring parser is self-contained and has fallback helpers when the SQL JSON implementation is omitted. |
| Unix `configure && make`, canonical or Autoconf bundle | The default library flags leave both features off. The `sqlite3` build adds `SQLITE_ENABLE_RTREE` through its shell flags. `--enable-rtree` enables the library feature, `--enable-geopoly` enables both, and `--all` also selects both. The Autoconf bundle builds from generated C and headers and lacks the canonical extension test tree. |
| Windows `Makefile.msc` | Its standard feature flags for a non-minimal build include both. This is a source observation. |
| Canonical Wasm and JNI recipes | The full Wasm and JNI recipes include R*Tree without enabling Geopoly. The bare-bones Wasm build undefines the R*Tree flag. [Wasm features][wasm-build] · [JNI defaults][jni-build] |
| Official Linux x64 tools ZIP | The delivered `sqlite3` reports `ENABLE_RTREE` and `ENABLE_GEOPOLY`. A fresh connection exposes `rtree`, `rtree_i32` and `geopoly`. |
| Silmaril corpus | The default pinned library recipe has neither feature flag. The separate `fts5-rtree` build profile enables R*Tree only. The corpus shell links to its chosen library. |
| `SQLITE_RTREE_INT_ONLY` | Both R*Tree module names use signed i32 coordinate storage. Internal query math and the public `sqlite3_rtree_dbl` ABI use signed i64. SQLite documents this option as deprecated and untested. The standard Geopoly profile uses floating-point index bounds. With both `SQLITE_ENABLE_RTREE` and `SQLITE_ENABLE_GEOPOLY`, the mixed SQLite 3.54.1 build compiles and registers Geopoly. In that characterized profile, `RtreeCoord.f` has integer type and the tested fractional index bounds truncate. Polygon payloads still use binary32. [Upstream option](https://sqlite.org/compile.html#rtree_int_only) · [Native replay](sqlite-spatial-native.md#build-and-registration-profiles) · [Geopoly model scope (#5614)](https://github.com/hiloopai/silmaril-lean/pull/5614) |

The built-in path runs `sqlite3RtreeInit` for each new connection. That
initializer registers the R*Tree modules and diagnostics and, when compiled
in, calls the file-local Geopoly initializer. In a split build, `rtree.c`
includes `geopoly.c`, which uses R*Tree internals. The split Geopoly
numeric parser uses the C library's `atof`, while the amalgamation uses
`sqlite3AtoF`. Fixture metadata should identify that choice as well as the
feature flags. The published amalgamation headers declare the R*Tree
callbacks independently of whether the linked library implements them.
[Build defaults][build-defaults] · [Configure dependencies][build-flags] ·
[Windows makefile][windows-build] · [Split object rule][split-build] ·
[Compilation guard][rtree-guard] · [Open-time registration][open-init] ·
[R*Tree registration and flags][rtree-init] · [Geopoly numeric parser][geo-parse] ·
[Compile options][options] · [Corpus build profiles](../../corpus/sqlite/build.sh)

The split source also has a non-core loadable entry
`sqlite3_rtree_init(db, pzErrMsg, pApi)`. A build of `rtree.c` with
`-DSQLITE_ENABLE_GEOPOLY` includes both extensions behind that entry.
The pinned source still needs the private core symbols `sqlite3GetToken`
and `sqlite3IntFloatCompare` in either split plug-in. The official Linux CLI
failed to load the split plug-in with an unresolved
`sqlite3IntFloatCompare`. A matching host built to export those symbols can
load it. A statically linked, non-core extension entry can also be registered
using `sqlite3_auto_extension`, subject to the same symbol dependency.
SQLite library applications separately control extension loading
per connection (off by default), and builds can omit the loader. The CLI
provides `.load`. [Entry point][load-entry] · [Tokenizer call][token-call] ·
[Rowid comparison][rowid-cmp] · [Private amalgamation defaults][c-private] ·
[SQLite loading guide][load-doc] · [Auto-extension API][auto-doc]

### Adjacent source

- `ext/misc/zorder.c` is the spatially relevant miscellaneous extension in
  the canonical archive. Build it separately as a loadable extension,
  entry `sqlite3_zorder_init`. No shell or amalgamation registration was
  found, and the official CLI exposed neither SQL name before loading.
  `zorder(X0,X1,...)` interleaves 63 bits into a signed SQL integer for
  2–24 dimensions, with input widths determined by dimension and index.
  `unzorder(Z,N,K)` extracts zero-based dimension `K`. Both coerce
  through SQLite's i64 reader. The source reports errors for invalid
  dimensions or index and for a coordinate with bits left over in encoding.
  Both are registered with `SQLITE_UTF8` alone. The released shell loaded
  this separate source successfully and returned `9, 1, 2` for
  `zorder(1,2)` and its two decoded coordinates. Morton coding is outside
  the first proof scope. [Pinned zorder.c][zorder]
- The extension tree also contains `ext/vec1`, a separate approximate
  nearest-neighbor vector search extension. The canonical ZIP includes
  its source. Its explicit `make vec1.so` build is independent of
  R*Tree and Geopoly. The source and registration audit found no upstream
  module here implementing a coordinate reference system, geodesics,
  or a general GIS geometry API. [Vec1 build rule][vec-build] ·
  [Canonical extension tree][ext-tree]
- SpatiaLite supplies an external GIS extension with its own SQL functions
  and geometry representations. OGC GeoPackage defines a SQLite container,
  geometry encoding and a particular RTree spatial index extension with
  schema and trigger requirements. SQLite's R*Tree can support that index.
  GeoPackage conformance, SpatiaLite, CRS and geodesic behavior, WKT/WKB
  compatibility and full RFC 7946 geometry processing are outside this audit's
  modeled interfaces. [SpatiaLite][spatialite] · [OGC GeoPackage][gpkg] ·
  [RFC 7946][geojson]

## R*Tree interface

| Entry point | Contract surface |
| --- | --- |
| `CREATE VIRTUAL TABLE ... USING rtree(id,minX,maxX,...,+aux)` and `rtree_i32` | Signed i64 key, 1–5 coordinate pairs, then optional `+name` payloads. Maximum 100 columns including key and bounds. Only the first token of each declaration is used. Aux type and constraints are ignored. Stored bounds read as SQL REAL for ordinary `rtree` and INTEGER for `rtree_i32`. |
| `INSERT`, `UPDATE`, `DELETE`, `SELECT` | NULL key on insert allocates a key. Other keys use i64 conversion. Duplicate keys enter conflict handling, including `REPLACE`. Reversed **stored** bounds raise a constraint. Writes can fail with `SQLITE_LOCKED_VTAB` while a cursor holds nodes. |
| Range queries | Key equality and usable `=`, `<`, `<=`, `>`, `>=` bounds predicates can be pushed into the virtual table. Closed-box overlap uses `row.min <= query.max` and `row.max >= query.min` per dimension. Containment uses `row.min >= query.min` and `row.max <= query.max`. Both are ordinary SQL predicates on stored bounds. |
| `rtreecheck(T)`, `rtreecheck(S,T)` | Inspect `main` or the named schema. Returns `ok` or a report string, with a SQL error for bad arity or an engine-level failure. Checks the node bounds and parent containment, and rowid and parent map consistency. `PRAGMA integrity_check` and `quick_check` can invoke the module's integrity hook. |
| `rtreenode(dim,blob)`, `rtreedepth(blob)`, `rtree_round(value,direction)` | Diagnostic functions. The first renders cell lists and interprets coordinates according to the build, with no per-table type argument. The second reads a node header's depth. The third is compiled only with `SQLITE_DEBUG` in a floating-point R*Tree build. |

The three shadow tables end in `_node`, `_rowid` and `_parent`. Payloads
live in the rowid shadow table. Treat these tables as implementation storage,
including when testing rename, drop, or transaction behavior.
[SQL initialization][rtree-ddl] · [Writes][rtree-write] ·
[Scans and constraints][rtree-filter] · [Planner][rtree-plan] ·
[Shadow storage][shadow] · [Diagnostics][rtree-diag] · [Integrity][rtree-check]

**C callbacks.** `sqlite3_rtree_geometry_callback` and
`sqlite3_rtree_query_callback` install named, variadic SQL functions on
one connection for `rtree_column MATCH name(args...)`. The legacy
`sqlite3_rtree_geometry` carries context, numeric parameters and
per-query user data with a cleanup hook. The scored
`sqlite3_rtree_query_info` adds the original SQL parameters, coordinates,
levels and queue counts, leaf rowid, parent's score and visibility,
and output score and visibility. Visibility codes are `NOT_WITHIN=0`,
`PARTLY_WITHIN=1` and `FULLY_WITHIN=2`. A nonzero callback return
propagates as an error. The scored registration also owns a context
destructor. The pinned SQL function returns a typed pointer consumed by
MATCH, using `sqlite3_result_pointer`. Some C comments still call the
carrier a BLOB. MATCH needs a usable top-level AND term. Multiple MATCH
terms share the queue and use the minimum score. [C callback header][rtree-header] ·
[Callback execution][callback-exec] · [Callback registration][callback-reg] ·
[MATCH documentation][match-doc] · [Pointer values][pointer-doc]

**Coordinate conversion.** In the floating-point path, the write converts
the SQL value to binary64, casts it to C `float`, compares with the
original binary64 value, and adjusts the binary32 bits by one representable
step if the cast landed on the wrong side. Lower bounds step down and
upper bounds step up. The pinned code handles signs separately and
adjusts only when the comparison calls for it. For the usual IEEE default
environment, sample `0.1` stores as about
`[0.099999994039535523, 0.10000000149011612]`, and `1e-46` as
`[0, 2^-149]`. On the official Linux CLI, `3.5e38` gave
`[maxFinite32, +Inf]`, with the symmetric negative result. Even reversed
inputs `(1.00000001, 1.0)` stored as `(1.0, 1.0)`. The documentation's
0.000012% expansion is guidance for containment query bounds. The same
point box at `0.1` matched a closed overlap query and was excluded by
an exact containment query on the original point bounds.
[Directed conversion][rtree-round] · [Roundoff documentation][rtree-round-doc] ·
[Upstream rounding tests][rtree-numeric-tests]

In the i32 path, SQLite first coerces through `sqlite3_value_int64`
and then saturates to `[-2147483648, 2147483647]` before the order check.
The CLI stored `(-3.9, 5.9)` as `(-3, 5)`, and NULL and nonnumeric
text coordinates as zero. In contrast, a coordinate equality
predicate with SQL NULL matches no row. Writes and query RHS conversion
have different code paths. In the ordinary build, scan evaluation uses
a binary64 numeric RHS even for `rtree_i32`. For i64 RHS magnitudes at
or above 2^48 it relaxes pushed strict comparisons and SQLite rechecks
the original comparisons. Rowid equality has its own integer/float
comparison. [i32 conversion][rtree-i32] · [Filter and rowid lookup][rowid-cmp] ·
[Scan conversion][rtree-scan-convert]

## Geopoly interface

`CREATE VIRTUAL TABLE ... USING geopoly(aux1,...)` exposes an integer
`rowid`, a required `_shape` column and auxiliary columns (up to 100
user-supplied columns in this build, with `_shape` additional).
A TEXT shape is encoded as a BLOB at write time. An admitted BLOB
can retain its original byte order. The 2D binary32 bounding box is indexed
in R*Tree shadow storage. Ordinary SQL writes maintain both.
A usable bare `geopoly_overlap(_shape,Q)` or `geopoly_within(_shape,Q)`
WHERE term can use an R*Tree candidate scan. The planner leaves the
polygon predicate for SQLite to re-evaluate after pruning. Rowid
equality can take precedence. An auxiliary filter by itself uses a
full scan. As observed on the official CLI, `rtreecheck('shapes')` gave
`Schema corrupt or not an rtree` on a normal Geopoly table, while
`PRAGMA integrity_check` gave `ok`. The helper infers dimensions from
the SQL-visible R*Tree columns. The PRAGMA requires module version 4
for the virtual-table integrity hook, and Geopoly registers version 3.
[Declaration][geo-ddl] ·
[Filter][geo-filter] · [Planner][geo-plan] · [Update][geo-update] ·
[Virtual table methods][geo-module] · [PRAGMA gate][pragma-check] ·
[Dimension inference][rtree-check]

| SQL function | Release interface |
| --- | --- |
| `geopoly_blob(P)`, `geopoly_json(P)` | Encode a polygon as a SQLite BLOB in native byte order or a closed JSON coordinate array as TEXT. |
| `geopoly_svg(P,...)` | TEXT `<polyline>` with the closing point and optional literal attribute text. Zero arguments return NULL. |
| `geopoly_area(P)`, `geopoly_ccw(P)` | Signed planar area. `ccw` returns a BLOB and reverses traversal if computed area is negative, retaining the first vertex. |
| `geopoly_bbox(P)`, `geopoly_group_bbox(P)` | Bounding rectangle as a BLOB, for one polygon or the aggregate of decoded polygons. The aggregate skips ordinary NULL input and returns NULL if it sees no admitted inputs. |
| `geopoly_xform(P,A,B,C,D,E,F)` | BLOB with coordinates `(A*x+B*y+E, C*x+D*y+F)` narrowed to binary32. No automatic orientation repair. |
| `geopoly_regular(X,Y,R,N)` | BLOB constructed with a sine approximation. It caps `N` at 1000 and requires `N >= 3` and `0 < R < 1e300` on the coerced values. This range includes radii greater than the largest finite binary32 value. |
| `geopoly_contains_point(P,X,Y)` | Implementation integer codes 0 outside, 1 on boundary, 2 inside. |
| `geopoly_overlap(P,Q)` | Sweep codes intended as 0 disjoint interiors, 1 partial overlap, 2 P within Q, 3 Q within P, 4 same polygon. See observed limits below. |
| `geopoly_within(P,Q)` | Maps overlap code 2 to 1 and code 4 to 2, everything else to 0 on a successful sweep. The direction is P within Q, as in the manual. The C comment above the function reverses it. |
| `geopoly_debug(flag)` | Direct-only, registered even in the release build, where it has no effect without `GEOPOLY_ENABLE_DEBUG`. |

The other Geopoly functions are registered UTF-8, deterministic and
innocuous, including the aggregate. Geopoly has no separate public
C geometry API in the release header. Use the host SQLite SQL and
extension APIs. [Conversion and rendering][geo-decode] · [Area and transforms][geo-area] ·
[Regular polygons][geo-regular] · [Bounding box and aggregate][geo-bbox] ·
[Point and within][geo-point] · [Overlap][geo-sweep] ·
[Function registrations][geo-reg]

### Input and observation boundaries

- The documented geometric domain is a simple, CCW, planar exterior
  ring. TEXT is a closed array of coordinate arrays, with at least
  four entries including the closure and fewer than 16,777,216. The
  parser compares closure after binary32 conversion and consumes but
  discards extra numeric ordinates. BLOBs have a 0 or 1 endian byte
  (the implementation requires that exact value), a 24-bit big-endian
  vertex count, then that many binary32 x/y pairs, with no duplicate
  closing point required. BLOB length and count must agree, with at
  least three stored vertices. A decoded value carries no proof of
  simplicity, orientation, nonzero area, or finite and in-range
  arithmetic. The source does not impose latitude/longitude bounds.
  [Geopoly format and limitations][geopoly-doc] · [Text parser][geo-parse] ·
  [BLOB decoder][geo-decode]
- Scalar polygon arguments of SQL NULL give NULL in the ordinary
  polygon-consuming functions. Numeric point or transform arguments
  use SQLite's value readers. The call `geopoly_contains_point(P,NULL,2)`
  gives 1 for the square `[0,4] × [0,4]`, because X reads as zero.
  A NULL `_shape` insert produced `SQLITE_ERROR` with
  `_shape does not contain a valid polygon`. On the same table,
  `WHERE geopoly_overlap(_shape,NULL)` planned an R*Tree scan and
  produced `SQLITE_ERROR` (`SQL logic error`), whereas
  `WHERE geopoly_overlap(_shape,NULL)<>0` full-scanned and returned
  zero rows. The filter decodes its query before reading candidates.
  Track prepare-time arity, scalar NULL, execution errors and
  resource errors as distinct observations. Individual decoder
  branches have different status handling. These observations
  cover SQL NULL and the cited calls. [Value readers][value-doc] ·
  [Decoder][geo-decode] · [Point function][geo-point] ·
  [Indexed filter][geo-filter] · [Update][geo-update]
- The overlap sweep skips vertical segments, sorts events by X and
  tests changes in the active Y ordering. It tracks polygon interior masks across strips and detects
  changes in segment order. Its slope expression starts with float operands before
  the result is assigned to a double. The predicates use exact machine
  comparisons. Test boundary contact independently from closed-box
  overlap, and treat the identity code as a sweep result.
  [Segment arithmetic][geo-segment] · [Sweep][geo-sweep] · [Within mapping][geo-point]

The official Linux x64 CLI gave the following polygon codes. In the
first six rows, P is the CCW square with corners `(0,0)`, `(4,0)`,
`(4,4)`, `(0,4)`.

| Q relative to P | `overlap(P,Q)` / `overlap(Q,P)` | `within(P,Q)` / `within(Q,P)` |
| --- | --- | --- |
| Strictly inside, `[1,3] × [1,3]` | 3 / 2 | 0 / 1 |
| Inside, sharing an edge segment, `[0,3] × [1,3]` | 3 / 2 | 0 / 1 |
| Exterior edge touch at x=4 or y=4 | 0 / 0 | 0 / 0 |
| Exterior vertex touch at `(4,4)` | 0 / 0 | 0 / 0 |
| Partial interior overlap, `[3,6] × [3,6]` | 1 / 1 | 0 / 0 |
| Same ring, cyclically shifted or with `(2,0)` inserted | 4 / 4 | 2 / 2 |
| P triangle `(0,0),(9,3),(0,6)`. Q inserts `(3,1)` between the first two vertices | 3 / 1 | 0 / 0 |

The shifted square encoded to different bytes while returning identity.
The triangle rings have the same region and signed area 27.0, with
exactly representable binary32 vertices. The differing edge
subdivision perturbs the slope/intercept sweep, so even this
small example falls outside a general mathematical identity theorem.
[Segment arithmetic][geo-segment] · [Sweep result][geo-sweep]

## Proposed model and evidence

- Start with pure closed axis-aligned boxes of dimension 1–5, signed i64
  keys and finite admitted coordinates. Prove intersection and
  containment laws for a flat collection. Separately relate an
  explicitly specified IEEE binary64-to-binary32 conversion to the
  directed stored bounds, and prove i64-to-i32 saturation properties
  including post-conversion ordering. Carry the hypotheses about
  input coercion, rounding environment and overflow into any SQL claim.
- Start Geopoly with a finite binary32 ring, a specified bounded binary
  codec, envelope and signed area on stated arithmetic hypotheses.
  Keep an exact planar specification for simple, nondegenerate rings
  and an implementation-facing model for the measured predicates.
  A refinement theorem needs explicit numeric and topology conditions
  for the actual C arithmetic, accounting for the subdivision case. Defer winding normalization, rendering,
  transforms, generators and arbitrary malformed or nonfinite inputs
  until their domains and results are specified.
- A later SQL adapter can observe values, errors and key sets and
  compare indexed against full-scan results over the admitted domain,
  with separate cases for the NULL/error difference. Fixture inputs
  should cover both endian encodings, signed subnormals, midpoint
  neighbors, range boundaries, i32 endpoints and clamped ordering.
  Polygon cases include strict and boundary-sharing containment,
  edge and vertex contact, crossings and both identity examples. Record source ID and
  feature flags and use explicit result ordering where compared.
- Tree balancing, serialized shadow-node invariants, SQL optimizer
  equivalence, callbacks and scores, concurrency, and whole-engine
  or external GIS compatibility require separate statements and
  evidence. An envelope theorem alone could justify a candidate filter
  on a specified model of boxes and rings.

The upstream source ships the R*Tree Tcl regressions and documentation
tests, including `rtree1.test` cases 25 and 26 for subnormal and
near-infinite rounding and i32 saturation, `rtreecheck.test` for
diagnostics, and `rtreedoc2.test` and `rtreedoc3.test` for both MATCH
callback interfaces. Geopoly appears in the guarded tail of
`rtreefuzz001.test` and in upstream fuzz infrastructure. These provide
less direct evidence for the Geopoly scalar result matrix than the
R*Tree documentation tests provide for boxes and callbacks. This
inventory uses ordinary geometric and SQL probes for that matrix.
[Upstream R*Tree tests][rtree-tree] · [Numeric cases][rtree-numeric-tests] ·
[Callback tests][callback-test] · [Guarded Geopoly test][geopoly-test]

## Validation

On Debian 13 x86-64 with GCC 14.2.0 and Tcl 8.6.16, the
canonical source built `testfixture` using
`configure --enable-geopoly --disable-readline` and `make -j2 testfixture`.
The generated `sqlite3.c` and `sqlite3.h` were byte-identical to the
release amalgamation. Running these upstream scripts individually with
`./testfixture "$src/ext/rtree/<name>.test"` reported zero errors in
24,948 tests across `rtree1`, `rtree3`, `rtree8`, `rtreeI`, `rtreeJ`,
`rtreecheck`, `rtreedoc`, `rtreedoc2` and `rtreedoc3`.

The Autoconf tarball built `sqlite3` and `libsqlite3.so` with
`configure --disable-readline`, both with and without
`--enable-geopoly`. The default CLI registered R*Tree and the default
library exported neither callback. With the flag the CLI and a new
library connection both registered all three spatial modules, and
the library exported both R*Tree callback functions. Direct
amalgamation builds compiled with GCC `-Werror` also confirmed
registration for the bare, Geopoly-flag-only, R*Tree integer-only
and Geopoly-with-`SQLITE_OMIT_JSON` profiles. The official Linux x64
CLI and the local Geopoly CLI produced byte-identical output for
the cited SQL probes, including the constraint and NULL errors.

[release]: https://sqlite.org/releaselog/3_54_1.html
[fossil]: https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76
[mirror]: https://github.com/sqlite/sqlite/commit/57520227c95396ce39ba6ecaac8d475b78dd3964
[download]: https://sqlite.org/download.html
[rtree-doc]: https://sqlite.org/rtree.html
[geopoly-doc]: https://sqlite.org/geopoly.html
[copyright]: https://sqlite.org/copyright.html
[options]: https://sqlite.org/compile.html
[load-doc]: https://sqlite.org/loadext.html
[auto-doc]: https://sqlite.org/c3ref/auto_extension.html
[value-doc]: https://sqlite.org/c3ref/value_blob.html
[pointer-doc]: https://sqlite.org/bindptr.html
[rtree-round-doc]: https://sqlite.org/rtree.html#roundoff_error
[match-doc]: https://sqlite.org/rtree.html#custom_r_tree_queries
[spatialite]: https://www.gaia-gis.it/fossil/libspatialite/index
[gpkg]: https://www.geopackage.org/spec140/#extension_rtree
[geojson]: https://www.rfc-editor.org/rfc/rfc7946

[license]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/LICENSE.md
[rtree-source]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c
[geopoly-source]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c
[rtree-header]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/sqlite3rtree.h
[c-gen]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/tool/mksqlite3c.tcl#L164-L177
[h-gen]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/tool/mksqlite3h.tcl#L135-L181
[build-defaults]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/autosetup/sqlite-config.tcl#L565-L584
[build-flags]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/autosetup/sqlite-config.tcl#L769-L827
[windows-build]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/Makefile.msc#L380-L396
[split-build]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/main.mk#L2472-L2473
[rtree-guard]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L56-L67
[open-init]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/main.c#L3674-L3694
[rtree-init]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L4365-L4408
[c-private]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/tool/mksqlite3c.tcl#L140-L150
[load-entry]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L4536-L4550
[token-call]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L3653-L3664
[rowid-cmp]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L1905-L1956
[zorder]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/misc/zorder.c
[vec-build]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/main.mk#L1790-L1823
[ext-tree]: https://github.com/sqlite/sqlite/tree/57520227c95396ce39ba6ecaac8d475b78dd3964/ext
[rtree-ddl]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L3668-L3794
[rtree-write]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L3159-L3299
[rtree-filter]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L1910-L2040
[rtree-plan]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L2077-L2161
[shadow]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L3454-L3549
[rtree-diag]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L3800-L3887
[rtree-check]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L4218-L4364
[callback-exec]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L1262-L1332
[callback-reg]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L4419-L4534
[rtree-round]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L3054-L3081
[rtree-i32]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L629-L639
[rtree-scan-convert]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L1968-L2021
[geo-parse]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L145-L291
[geo-decode]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L294-L402
[geo-area]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L444-L560
[geo-regular]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L563-L623
[geo-bbox]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L625-L773
[geo-point]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L776-L881
[geo-segment]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L910-L969
[geo-sweep]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L1070-L1212
[geo-ddl]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L1239-L1330
[geo-filter]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L1369-L1487
[geo-plan]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L1490-L1549
[geo-update]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L1610-L1737
[geo-module]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L1746-L1794
[geo-reg]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/geopoly.c#L1797-L1846
[pragma-check]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/pragma.c#L2169-L2195
[rtree-numeric-tests]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree1.test#L816-L874
[callback-test]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtreedoc2.test
[geopoly-test]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtreefuzz001.test#L1197-L1209
[rtree-tree]: https://github.com/sqlite/sqlite/tree/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree
[wasm-build]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/wasm/GNUmakefile#L435-L471
[jni-build]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/jni/src/c/sqlite3-jni.c#L61-L76
