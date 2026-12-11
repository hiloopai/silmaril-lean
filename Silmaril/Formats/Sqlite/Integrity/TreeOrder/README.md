# Observing leaf inversions in a branched rowid tree

[TreeOrder.inspectTarget](Defs.lean) returns evidence of damage or a stop.
It can continue to logical diagnostics when one table has distinct-key
inversions inside its leaves and every separator still divides the keys
correctly. A clean image gives `.base .strictReadSucceeded`. There is no
success verdict or path to replay.

```lean
-- k is a zero-based catalog position. supply : LeafOrder.Supply
let x ← TreeOrder.inspectTarget file k supply limits
let selected := x.batch.observe profile budget
return (selected.atoms, selected.render)
```

## Evidence required before any budget

- [LeafOrder.prepareWith](../LeafOrder/Defs.lean) requires a strict
  `.layout` stop at the selected root. It independently reads page 1,
  recovers every catalog root, uses the [Wire assembler][wire] on the
  same bytes and checks ownership of the complete forest. The caller
  supplies a closed immutable main image without a hot journal.
- The selected rowid tree must have uniform depth greater than one,
  within the existing reader limits and `Tree.maxLevels` (20). Each
  page passes the shared space check. Cell numbers, kinds, counts
  and leaf payload headers are checked. Page 1 and all other roots
  retain the [single-leaf profile](../LeafOrder/README.md). No freelist,
  reserved tail, auto-vacuum, overflow, freeblocks or fragments.
- `route?` checks the ordered child vector, every left pointer and the
  rightmost pointer. It retains all separator sites and nonempty,
  distinct-key leaf runs in forward order. `ranges` checks **every**
  signed rowid against its open lower and closed upper bound. The
  outer range includes both signed 64-bit endpoints. `walk` requires
  exact correspondence with the row and separator keys of the original
  Wire entries and at least one local inversion.
- Only then does [OwnerReport.select](../OwnerReport/README.md) check
  the proposed declarations, roles, complete coverage and fresh-schema
  order. Its existing limit of three user tables and canonical profile
  still apply. Logical producers consume the original assemblies.
  Failures in any producer, physical check or resource limit stop the
  whole observation, including at cap 1. No payload is reconstructed
  from the list of visits.

The root-leaf entry points are unchanged. The shared `LeafOrder.Inversion`
record now carries a page number, defaulting to the root in record syntax.
Positional constructors take a fourth argument.

## Pinned order and budget

[SQLite 3.54.1][pin] [visits the roots][roots] in the order supplied by
the pragma. For the indexed control the vector is `[2, 3, 1]`. Both
modes [visit the right subtree first][walk], then separators in decreasing
cell number, each followed by its left subtree. A separator must be
strictly below the key returned from the right. The left subtree inherits
the separator as an inclusive upper bound. At a leaf the last key may
equal the bound. Moving left compares against the immediate neighbor,
updating the bound even after an error. A complete child returns its
first key, which can differ from the minimum when damaged. Rowid
interior cells contribute no rows. [Forward cursor iteration][next]
skips separators and preserves leaf pointer order.

[Each physical message][append] costs one slot. [IntegrityCk][opcode]
and the [pragma result loop][result] emit the selected lines in one SQL
row before [index counts and row checks][pragma]. SQLite can end its
walk when the budget is spent. Here the checks finish before mode
selection and truncation. A zero remainder spends no further slots.

## First discriminators

The stock 40-row table has root 2, index root 3 and ten leaves. Swapping
the last two pointers on page 13 gives `[37, 38, 40, 39]`. With the
complete index both modes report just this SQL row.

```text
*** in database main ***
Tree 2 page 13 cell 2: Rowid 40 out of order
```

Restoring the stock 39-entry index makes the remaining budget observable.
The next sites in reverse traversal are root 2 cell 8 and page 12 cell 3.
The table shows the **additional** output at successive caps. Cap 1
always gives the row above. “Count” is `wrong # of entries in index ix`.
“Missing” is `row 39 missing from index ix` in full only.

| Separator at root cell 8 | Cap 2 | Cap 3 | Cap 4 | Observer |
| --- | --- | --- | --- | --- |
| 36 | Count | Missing | No addition | Observes |
| 37 | Append `Tree 2 page 2 cell 8: Rowid 37 out of order` to row 1 | Count | Missing | `.interval` |
| 35 | Append `Tree 2 page 12 cell 3: Rowid 36 out of order` to row 1 | Count | Missing | `.interval` |

The last two logical tails are SQLite-only. [Debit](Debit/README.md)
separately models the physical comparisons and their stopping points.
A stronger discriminator puts
`[38, 37, 39, 40]` on page 13. SQLite returns 38 to the parent and
gives **identical diagnostics** for separators 36 and 37, including
the page 13 cell 0 inversion and full's missing ordinal 40. Key 37
violates the open lower bound in the second image. The observer refuses
it even though the reference emits no additional physical line.

## Checked laws and reproduction

[Public theorems](Thms.lean) concern the Lean model. `coverage`,
`scope`, `branch_layout`, `rejected` and `no_snapshot` establish
the physical profile, exact root coverage and impossibility of a strict
snapshot on the same bytes and limits. `child_schedule` orders complete
subtrees. `local_sites` and `local_order` identify the descending
pointer positions. `separated` gives the shared signed order relation
for **all** pairs from different visits. `boundary_schedule` and
`schedule_checked` recover exactly the modeled local messages from
the recursive boundary comparisons. `interval_stop` and `walk_stop`
exclude continuation on an invalid interval.

`forward`, `logical_ids` and `logical_count` relate the original
entries and a successful table decode to the visits. `visible` and
`finite_rows` give the grouped physical prefix followed by counts
and mode-selected rows under one issue budget. The shared
[batch laws](../LeafOrder/Thms.lean) recover both modes from unlimited
full and smaller caps from larger caps in the same mode. Rendered rows
need not be prefixes. Quick need not be a prefix of full.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.TreeOrder.Thms sqlite-owner-report-regression
python3 -I tests/formats/sqlite-owner-report/check.py
```

The [harness][tests] checks the binary, library, source ID and
[fixture hashes][hashes]. It compares exact SQL strings at 0–9,
default and unlimited (shell limit 2147483647 on these finite inputs).
The three-level control has 360 records, 90 leaves and 89 separators.
The first error is on page 94, the second on page 3. Other controls
stop on incomplete roles, repeated children, duplicate rowids, a
fragment, index disorder and exhausted reader limits. The traversal
is derived from source and Wire evidence. The shell exposes messages
and root vectors, not a log of every visit. These comparisons establish
finite agreement only. Separator, link, space and other structural
failures require separate evidence before any logical continuation.

[pin]: https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76
[wire]: ../../BTree/Wire/Tree/Defs.lean
[roots]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83994-L84067
[walk]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83647-L83903
[next]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L79108-L79161
[append]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83390-L83415
[opcode]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L103738-L103750
[result]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L145701-L145708
[pragma]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147035-L147476
[tests]: ../../../../../tests/formats/sqlite-owner-report/check.py
[hashes]: ../../../../../tests/formats/sqlite-owner-report/fixtures.sha256
