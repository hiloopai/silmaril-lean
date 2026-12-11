# SQLite R*Tree boxes and queries

`Silmaril.Machine.SQLite.Spatial.RTree.Thms` is the public entry point for the
extensional model. A `Box Axis Coord` has ordered, inclusive endpoints on each
axis of a linearly ordered coordinate domain. Use `Fin n` for n dimensions.
The geometry also works over other axis types, including an empty axis type.
SQLite tables in the pinned source have one to five coordinate pairs.
[Lean API](../../../Silmaril/Machine/SQLite/Spatial/RTree/Thms.lean) ·
[SQLite dimension limit](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L135-L136)

## Geometry and SQL endpoint predicates

A point belongs to a box when it is between the two endpoints on every axis.
Overlap means sharing a point, inclusive containment means including every
point of the inner box, and degeneracy means some axis has equal endpoints.
The overlap theorem constructs a common point from the greater lower endpoint
on each axis. Two boxes are disjoint exactly when some axis has a strict gap.
Boundary contact therefore counts as overlap.

`Query.SqlMatches` uses conjunctions of numeric comparisons after reading the
stored row and obtaining the query parameters in the comparison domain. On
each axis the fragment uses these SQL conditions, with `lo` and `hi` naming
the stored row columns.

| Query | SQL conditions on one axis |
| --- | --- |
| Point membership | `lo <= :p AND hi >= :p` |
| Overlap | `lo <= :q_hi AND hi >= :q_lo` |
| Contained within | `lo >= :q_lo AND hi <= :q_hi` |

`Query.sqlMatches_iff` proves equivalence with the abstract geometric relation
on the same coordinate values. A `Store` is a finite map keyed by identity
(`Int64` for SQLite). `Store.query` gives membership in the result set of
identities. Query windows and points keep their comparison-domain values
independently of the row's storage format.
[Definitions](../../../Silmaril/Machine/SQLite/Spatial/RTree/Defs.lean)

## Pinned SQLite profiles

The source reference is SQLite **3.54.1**, Git
`57520227c95396ce39ba6ecaac8d475b78dd3964`. The remote version tag points to
that commit. The SHA3-256 of the raw Fossil manifest is
`555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`,
matching the Git mirror's `manifest.uuid` and the source ID returned by the
release amalgamation. The manifest's `ext/rtree/rtree.c` entry matches the
downloaded file's SHA3-256
`b8b0da37575926570672d163b8ce6f4556e51cdcd0ce072d0e70a0711b57258a`.
The repository's `sqlite3.c` matches the public release archive's `sqlite3.c`
at SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`.
[Git tag](https://github.com/sqlite/sqlite/tree/version-3.54.1) ·
[Raw Fossil manifest](https://www.sqlite.org/src/raw/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76) ·
[Release amalgamation](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip)

- In a floating-enabled build, `rtree` gets each input from
  `sqlite3_value_double` and casts to C `float`. If that cast moves a lower
  endpoint up or an upper endpoint down, the corresponding
  `rtreeValueDown` or `rtreeValueUp` uses the sign bit to move one
  representable step outward. With ordinary IEEE binary64/binary32 and a
  nearest binary32 cast whose bracketing values are finite normal values, the
  stored endpoints enclose the supplied binary64 values. Each outward error is
  at most the gap between the two bracketing binary32 values for that endpoint.
  A representable endpoint stays exact. This is a source-level account. The
  Lean results assume enclosure or explicit endpoint bounds on numeric
  values. [Conversion](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L3054-L3081) ·
  [Row construction](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L3206-L3228)
- In the same build, leaf comparisons widen a stored binary32 endpoint or a
  signed-32 integer endpoint exactly to binary64. Numeric right-hand
  parameters enter the leaf comparison as doubles. In particular a binary64
  window parameter keeps its value even between adjacent binary32 endpoints.
  At the public column boundary a real coordinate is returned as a double
  and an integer coordinate as an SQL integer.
  [Decoding](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L1223-L1256) ·
  [Leaf comparison](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L1395-L1419) ·
  [Parameters](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L1972-L2018) ·
  [Column results](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L1797-L1821)
- `rtree_i32` stores signed-32 integers. In a `SQLITE_RTREE_INT_ONLY`
  build, the `rtree` module also uses signed-32 storage and leaf comparisons
  widen to signed-64 integers. `I32.encode` checks the signed-32 domain of each
  ordered input box. Successful encoding preserves every endpoint exactly
  under `I32.StoredBox.observe`, so the inclusive SQL predicates agree with
  geometry for integer parameters preserved by the comparison profile. The
  Lean check's failure means the input is outside that exact domain. SQLite
  itself obtains an integer via `sqlite3_value_int64` and clamps it to the
  signed-32 interval. [Integer conversion](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L628-L640) ·
  [Comparison types](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L220-L233) ·
  [Module registration](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/ext/rtree/rtree.c#L4391-L4403)

The exact box describes already-interpreted values supplied for storage.
The stored box describes the values observed after storage and widening.
Public SQL coercions and affinity, NULL/text/blob, NaN and infinities,
subnormal or overflowing float conversion, nonstandard floating-point
environments, invalid boxes, virtual table planning and constraint
pushdown, page layout and traversal, and `MATCH` callbacks are outside this
model. It covers the listed inclusive numeric SQL fragment.

## Answers under enclosure and bounded error

`Store.Encloses` requires the same identities on both sides and a stored box
enclosing each corresponding exact box. Every exact point or overlap hit is
a stored hit. Every stored contained-within hit is an exact hit. When all
paired boxes are equal, all three query results agree.

The reverse directions for overlap and contained-within can fail. Insert
row 1 with both endpoints at 16777217 into a one-axis `rtree` table. SQLite
3.54.1 stores `[16777216, 16777218]`. An overlap query for the point 16777216
returns row 1, although the exact box is disjoint. A contained-within query
for `[16777217, 16777217]` misses row 1, although it contains the exact box.
Both results are checked on a singleton store in Lean.
[Regression cases](../../../Silmaril/Machine/SQLite/Spatial/RTree/Tests.lean)

`Box.EndpointError` assumes the following bounds separately on each axis,
with `L` and `U` the outward lower- and upper-endpoint error budgets.

```text
exact.lo - L <= stored.lo <= exact.lo
exact.hi <= stored.hi <= exact.hi + U
```

A stored overlap implies `exact.lo <= q_hi + L` and
`q_lo <= exact.hi + U` on every axis. A strict gap exceeding the facing
endpoint's budget on any axis excludes the stored hit. Equality can
still produce a boundary overlap. For contained-within, the stored row is
guaranteed to hit if `q_lo + L <= exact.lo` and `exact.hi + U <= q_hi` on
every axis. These are sufficient margins for fixed query bounds.

## Checks

```sh
make check CHECK_TARGETS=+Silmaril.Machine.SQLite.Spatial.RTree.Tests
```

For a Lean-only run, use
`lake build --wfail +Silmaril.Machine.SQLite.Spatial.RTree.Tests`.
The test module checks contact, separation, identity lookup, both widened
query counterexamples, the error margins and the integer domain limits.
It also audits the model and proof modules for transitive axioms, allowing
only `propext`, `Classical.choice`, and `Quot.sound`.
