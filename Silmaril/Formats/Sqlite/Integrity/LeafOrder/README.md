# Observing an inverted rowid leaf

[LeafOrder.inspectTarget](Defs.lean) returns an observation of **damage**
or a stop. It works on one closed, immutable main image with no hot
journal. It has no pass result, strict snapshot, replay or write API.

## From rejected bytes to observations

```lean
-- k is a zero-based catalog position. supply : LeafOrder.Supply
let x ← LeafOrder.inspectTarget file k supply limits
let selected := x.batch.observe profile budget
return (selected.atoms, selected.render)
```

1. `prepare file k limits` requires the strict read to fail with
   `.layout` at the root of slot `k`. A successful strict read gives
   `.strictReadSucceeded`, even if the image has logical errors.
   Other physical failures and reader limits remain stops.
2. Rerun freelist admission and strictly read page 1. For **every**
   decoded cell in catalog order, apply `WholeImage.rootOf?` and
   the [shared Wire assembler][wire] on the admitted image. The
   resulting `Prepared` contains a `Frame` with the original cells,
   per-root reader equalities, layout checks and whole-image ownership.
   The selected rowid leaf fails order. Every other root passes layout.
3. `supply` sees only an [OwnerReport.Catalog](../OwnerReport/Defs.lean).
   Each numbered site contains a complete decoded cell, root and
   physical family. Propose owners and their secondaries in scan order
   using the existing declaration and metadata bindings. No template
   or historical data is required. `OwnerReport.select` checks exact
   declarations and roles, complete slot coverage, distinct roots
   including page 1, ordinary distinct names and the traversal schedule.
   A `Selection` alone carries no physical evidence.
4. `finish` requires distinct signed rowids and a nonempty inversion
   list. It runs every existing logical producer on the **target**
   assemblies. Unsupported records, failed index projections and
   disagreements stop the observation at every budget. No logical
   result is inferred from a strict failure alone.

All trees including page 1 must be single leaves with covered spans,
complete numbered cells, payload header bytes at least 2, and no
freeblocks, fragments or overflow. No reserved tails, freelist or
auto-vacuum. The [schedule](../OwnerReport/README.md) assumes a fresh
main schema with at most three user tables and the existing canonical
declarations. No automatic indexes, clustered secondaries, table filters
or other connection histories. The caller still supplies role candidates
and index metadata. This interface does not discover arbitrary SQL.

## Template compatibility

`inspect plan bad file limits` remains available. It uses the same
`prepare` and `finish` and additionally requires equality of the
template and target catalog views. This checks every decoded cell
including rowid, SQL, names, owners and roots, plus the storage
families. The template supplies no trees, counts, issues or verdict.
Physical preparation now precedes template comparison. For inputs
failing both, a physical stop can therefore precede a catalog stop.

Changing a supported declaration calls for new matching candidates.
The target-only entry point has no earlier catalog to compare against.
It refuses a stale witness and may report the new interpretation with
a fresh one. Callers needing an exact previous catalog can pin that
view in the supplier or use the template entry point.

## Pinned SQLite traversal

In [SQLite 3.54.1][pin], both modes build the [root vector][pragma]
in table-hash and per-owner index-link order. The schema tree is last
in this profile. [sqlite3BtreeIntegrityCheck][btree] checks the
freelist and header, visits roots while slots remain, saves counts and
checks unreferenced pages. [checkTreePage][page] counts leaf cells,
then walks the pointer array from right to left. The last key may equal
the signed maximum. Moving left, a key greater than or equal to its
right neighbor produces an error. The bound updates even after an error.
[Coverage checks][space] follow the cell walk. In the logical phase
[Rewind and Next][rows] scan [forward][next] through the same pointer
array. A missing-key ordinal can change even if the index is untouched.

[checkAppendMsg][append] charges one slot and joins messages with a
newline. Register 1 starts at the effective limit minus one.
[IntegrityCk][opcode] passes register 1 plus one to the b-tree check.
For `k > 0` errors it subtracts `k - 1` from register 1. The pragma
prefixes the database header and emits **one** [result row][result].
It halts when the register is zero, otherwise it decrements once and
continues with all index counts, then the row loops. Thus `k` physical
issues cost `k` slots. Allocation, I/O and interrupt failures are
outside this model. SQLite can short-circuit traversal. The observer
requires complete evidence before offering any budget.

## First discriminators

For creation order `r, t, ix`, the root vector is `[3, 2, 4, 1]`.
The damaged leaf contains `[33, 22, 11]`. Both modes agree through
the count phase.

| Limit | Exact additions to the observation |
| --- | --- |
| 1 | First SQL row starts with `*** in database main ***` and a newline, then `Tree 2 page 2 cell 1: Rowid 22 out of order` |
| 2 | Append a newline and `Tree 2 page 2 cell 0: Rowid 33 out of order` **inside that row** |
| 3 | Second SQL row is `wrong # of entries in index ix` |
| 4 | Third row is `row not in PRIMARY KEY order for t` in full or `NULL value in t.a` in quick |

Full eventually reports `row 1 missing from index ix`. Before the
inversion it was row 3. For `t, r, ix` the vector is `[3, 4, 2, 1]`
and the row loop starts with `NULL value in r.x` in both modes.

Changing the inverted leaf's fragment count to 1 leaves caps 1 and 2
unchanged. At cap 3 SQLite appends `Fragmentation of 0 bytes reported
as 1 on page 2` to the first row and delays the count until cap 4.
The same strict layout stop now gives `.outside` here. A matching
low-limit prefix alone cannot justify continuation.

## Checked laws and reproduction

[Thms.lean](Thms.lean) relates the modeled observations.

- `no_snapshot` rules out even the existence of a strict
  `WholeImage.Snapshot` on the same target and reader limits.
  `catalog_unique` pins the entire catalog by those inputs.
- `supplied` identifies the exact proposed roles on success.
  `target_stop` preserves preparation errors. `template_mismatch`
  stops the compatibility entry point on different catalog views.
- `prepare_complete` reconstructs preparation from any frame.
  `from_witness` recovers the same uncapped, tagged batch from a
  damage witness if the supplier proposes its roles. It needs no
  independent success assumption. `overlap` equates both outcomes,
  including stops, when prepared catalogs and proposed roles match.
  Equality holds before mode selection, capping and rendering.
- `slot_read`, `coverage`, `selected`, `plain_layout`, `layout` and
  `rejected` pin the target assemblies and strict failure.
- `cells`, `entries`, `sites` and `right_to_left` relate the forward
  rowids and exact descending error sites. `original_groups` and
  `produced` relate the reused producers to each scheduled owner.
- `cap_atoms`, `cap_cap` and `cap_render` compose on tagged issues.
  `finite_rows` spends remaining slots on counts, then mode-projected
  rows. A raw remainder of zero stays zero. Only the public zero limit
  selects the default 100. `physical_visible` and `rendered_length`
  guarantee a physical row at every public budget on a damage witness.
- `recover` derives both modes from unlimited full. `recap` goes
  from larger to smaller effective limits **within one mode**. Neither
  a prefix of rendered rows nor a quick prefix of full is required.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.LeafOrder.Thms sqlite-owner-report-regression
python3 -I tests/formats/sqlite-owner-report/check.py
```

The [harness][tests] checks the binary hashes and source ID, both
[fixed mixed catalog orders][hashes], separated signed inversions,
a single inversion and 101 inversions in one row. It checks the old
and target-only entries against each other. Two more inputs rename
the indexed column using page 1 alone. Old metadata is refused and
fresh target metadata changes the NOT NULL message. Wrong roles,
owners, ordering, omitted slots, repeated or missing physical roots
and unclaimed pages all stop. The harness compares exact
strings and issue counts for both modes at limits 0–9, default and
unlimited. For unlimited, the shell uses 2147483647, sufficient on
these finite cases. Counts are inferred from physical lines and
logical rows on these fixtures. The proofs concern the Lean model.
They do not establish SQLite equivalence or arbitrary damaged-file
continuation. [TreeOrder](../TreeOrder/README.md) separately checks
ordered child visits and signed intervals on one branched rowid tree.
The two leaf entry points here still require single leaves.

[pin]: https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76
[wire]: ../../BTree/Wire/Tree/Defs.lean
[pragma]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147035-L147144
[btree]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83994-L84067
[page]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83647-L83779
[space]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83817-L83895
[rows]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147145-L147476
[next]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L79143-L79161
[append]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83390-L83415
[opcode]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L103738-L103750
[result]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L145701-L145708
[tests]: ../../../../../tests/formats/sqlite-owner-report/check.py
[hashes]: ../../../../../tests/formats/sqlite-owner-report/fixtures.sha256
