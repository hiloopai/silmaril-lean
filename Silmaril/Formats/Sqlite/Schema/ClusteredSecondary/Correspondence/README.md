# Complete secondary records of a clustered table

Import [`Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Correspondence.Thms`](Thms.lean).
The [executable specification](Defs.lean) consumes the existing
[two-tree binding](../README.md). The namespace is
`Silmaril.Formats.Sqlite.Schema.ClusteredSecondary`.

## Comparing the two traversals

`b.owner.rows?` restores every primary row. `b.tuples?` decodes every
secondary record and checks its width. `Owner.rows_iff` and
`Binding.tuples_iff` relate the resulting lists position by position
to the unchanged assemblies. `tuple_iff` separates decoding with
`decodeTuple?` from the width requirement.

| `b.corresponds?` | Meaning |
|---|---|
| `none` | Primary projection failed, a secondary record did not decode, or its width was wrong. Both original traversals remain available. |
| `some false` | Both projections succeeded. At least one complete tuple has the wrong number of copies. |
| `some true` | Both projections succeeded and the actual list is a permutation of the complete expected list. |

Equality is total storage-value equality component by component. In
particular, NULL equals NULL and differs from integer zero. A secondary
value of an unexpected storage class survives decoding and can witness
a mismatch. There is no SQL predicate evaluation, affinity conversion,
comparison by encoded bytes or SQL UNIQUE test.

| Declared index | Full `b.project r` | Gathered PK |
|---|---|---|
| (a,b) | (a,b) | (b,a) |
| (v,a) | (v,a,b), with nullable v | (b,a) |

## Equivalent checks

The only multiset predicate is `List.Perm`. The older
[Integrity.IndexCorresponds](../../../Integrity/Index/Defs.lean) uses
the same predicate on entries ending in a rowid. Its row projection
does not apply to these clustered keys.

```lean
theorem Binding.aggregate_iff (b : Binding s) (rows : List Clustered.Row)
    (actual : List (List Value)) :
    actual.Perm (rows.map b.project) ↔ actual.length = rows.length ∧
      ∀ xs ∈ rows.map b.project, (rows.map b.project).count xs ≤ actual.count xs
```

Supply both successful projections via `corresponds_iff` or
`mismatch_iff`. The finite lower-bound check accounts for every copy.
Equal totals then exclude any surplus, including unrecognized tuples.
`mismatch_witness` gives the converse in terms of unequal counts.

- `pairing_iff` pairs occurrences by permuting the owner rows into
  secondary traversal order. It does not permute the physical trees.
- `actual_row` yields a row in the supplied owner list with exactly the
  actual projection and recovers its signed key in primary order.
- `projected_nodup` uses PK recovery to show that distinct owner keys
  give distinct projections. With `Clustered.UniqueKeys rows`,
  `membership_iff` reduces correspondence to equal totals plus
  membership of every row's full projection. Without distinctness,
  the lists [x,x,y] and [x,y,y] defeat even two-way membership.

These laws require no sorting. Neither stream's key order, primary
uniqueness nor the validity of a seek follows from the comparison.
The reference implementation materializes both lists and decides
permutation. It has no caller in binding, reports, admission or VACUUM.

## Pinned controls

The [driver](../../../../../../tests/formats/sqlite-clustered-correspondence/check.py)
checks the [3.54.1 source pin](../../../../../../corpus/sqlite/releases.toml)
and three stock image hashes. The [controls](../../../../../../tests/formats/sqlite-clustered-correspondence/Check.lean)
compare decoded records directly.

| Edit | Witness |
|---|---|
| Omit (22,5,4) | Expected once, absent |
| Append (22,5,6) | Extra tuple, PK (6,5) absent |
| Replace (22,5,4) by (23,5,4) | Same recovered keys, stale v |
| Replace (22,5,4) by another (22,5,-3) | Same total, deficit and surplus |
| Swap leaf pointers | Changed traversal, equal multiset |
| Two decoded fields, reserved serial type, or NULL primary component | Comparison stops |
| Change interior (NULL,39,961) to (0,39,961) | Exactly one tuple changed, all recovered keys unchanged |

[Wire traversal](../../../BTree/Wire/Tree/Defs.lean) interleaves index
interior payloads with child entries. The 120-row fixture checks two
interior records and three leaf children on **each** tree. Each live
interior payload occurs exactly once in the corresponding stream.
Independent expected lists cover every ordinal in opposite orders.
This regression exercises one level of interior pages. The laws use the
bound assembly's entries and do not prove the reader correct for
arbitrary files or establish SQLite diagnostic behavior.

```sh
set -eu
tmp=$(mktemp -d)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
cc "$src/shell.c" "$src/sqlite3.c" -ldl -lm -lpthread -o "$tmp/sqlite3"
lake build --wfail +Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Correspondence.Thms
python3 -I tests/formats/sqlite-clustered-correspondence/check.py "$tmp/sqlite3"
python3 -I tests/formats/sqlite-clustered-secondary/check.py "$tmp/sqlite3"
```
