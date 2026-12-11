# Secondary order on a bound clustered table

Import [`Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Order.Thms`](Thms.lean).
The [observations](Defs.lean) extend
[`Schema.ClusteredSecondary.Binding`](../README.md). They use the existing
[correspondence](../Correspondence/README.md) and
[Integrity key order](../../../Integrity/Index/Defs.lean).

## Observe the original traversal

`Binding.binary_asc` proves the effective collation and direction of
every resolved field. Compare the entire tuple lexicographically.

| Declared key | Complete comparison key | Recovered PK |
|---|---|---|
| (a,b) | (a,b) | (b,a) |
| (v,a) | (v,a,b) | (b,a) |

`Integrity.entryOf` maps NULL to bottom and signed integers to their
exact integer values. `entryOf_inj` proves that equal keys on successful
conversions imply equal decoded tuples. Ties on the declared prefix
alone can leave different auxiliary fields. Tied complete projections
can also hide differences in owner columns absent from the index.

`Binding.orderKeys_iff` gives two position-preserving relations from
the bound assembly's entries through the decoded tuples to the full
comparison keys. Wire interleaves the secondary interior records with
the children. No filtering or sorting takes place on this path.

| Stage | Observation |
|---|---|
| Physical read or catalog binding fails | No binding to inspect |
| `b.ordered? = none` | Secondary decode, width or INTEGER/NULL conversion failed |
| `b.ordered? = some false` | A descent or repeated complete key |
| `b.ordered? = some true` | Strict pairwise order of the complete keys |

The adjacent check is independent of owner projection. An unsupported
secondary storage class can still witness a correspondence mismatch.
NULL in a key position is comparable but cannot match a projected
non-nullable PK component.

## Compare with the sorted owner projection

```lean
theorem Binding.sorted_of_unique_iff (b : Binding s) (rows : List Clustered.Row)
    (owner : b.owner.rows? = some rows) (unique : Clustered.UniqueKeys rows) :
    b.corresponds? = some true ∧ b.ordered? = some true ↔
      b.tuples? = some (b.sortedProjection rows)
```

`Binding.sorted_iff` drops the uniqueness assumption and adds
`(rows.map b.project).Nodup` on the right. Distinct complete projections
are exactly what strict order needs. With (v,a,b), a repeated PK and
different v can yield distinct tuples.

The [proof](../../../../../Proofs/Formats/Sqlite/Schema/ClusteredSecondary/Order.lean)
pairs occurrences via correspondence. Totality and transitivity order
the reference merge sort. Antisymmetry on comparison keys and injectivity
on supported tuples turn ordered permutation into sequence equality.
No antisymmetry on owner rows is required.

Integrity can observe `ordered?` and `corresponds?` separately, alongside
the independent primary order and uniqueness checks. A VACUUM consumer
can compare a separately bound traversal with the sorted full projection
after establishing owner row correspondence. These laws give no seek,
rebuild or publication authorization. They cover these two layouts only.
They establish no general equivalence with SQLite comparisons or diagnostics.

## Pinned controls

The [driver](../../../../../../tests/formats/sqlite-clustered-order/check.py)
reuses the SQLite 3.54.1 correspondence images, hashes and checks.
[Lean controls](../../../../../../tests/formats/sqlite-clustered-order/Check.lean)
include a proof that NULL precedes every integer regardless of later fields.

- Both clean layouts and a 120-row interior traversal match the sorted projection.
- Swapping a NULL and an integer, reversing a tied (22,5) prefix, or
  exchanging the two interior payloads preserves correspondence and
  fails strict order. The interior swap changes only ordinals 38 and 76.
- A stale indexed value can preserve strict order and fail correspondence.
- A repeated owner PK with different v passes both observations. An exact
  duplicate matches the sorted sequence but fails strict order.
- Missing page, invalid primary row, wrong secondary width, invalid
  encoding and decodable BLOB exercise different failure boundaries.

```sh
set -eu
tmp=$(mktemp -d)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
cc "$src/shell.c" "$src/sqlite3.c" -ldl -lm -lpthread -o "$tmp/sqlite3"
lake build --wfail +Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Order.Thms
python3 -I tests/formats/sqlite-clustered-order/check.py "$tmp/sqlite3"
```
