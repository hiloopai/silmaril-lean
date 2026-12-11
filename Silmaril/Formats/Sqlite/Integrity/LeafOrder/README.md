# Observing an inverted rowid leaf

[LeafOrder.inspect](Defs.lean) returns a witness of **damage** or a stop.
It has no pass result. It is separate from the strict reader, integrity
verdicts and all replay and write gates.

## Inputs and evidence

Use a closed, immutable main database with no hot journal. Supply an
[OwnerReport.Plan](../OwnerReport/README.md) on a **separate** strictly
read template and the suspected catalog slot. The template need not
have the same data. Only the catalog, roles and schedule are reused.

```lean
-- a : OwnerReport.Plan s, bad : OwnerReport.Slot s
let d ← LeafOrder.inspect a bad file limits
let selected := d.batch.observe profile budget
return (selected.atoms, selected.render)
```

- `Frame.rejected` requires the target's actual strict read to fail
  with `.layout` at this root. A successful strict read gives
  `.strictReadSucceeded`, even if the image has logical errors.
- The observer reruns freelist admission and reads page 1 strictly on
  the target. `Frame.catalog` checks equality of the **entire decoded
  cell list**, including catalog rowids, SQL, names, owners and roots.
  The [shared Wire assembler][wire] reads every slot from the admitted
  target image. Root, family, layout and whole-image ownership are
  checked on those assemblies. No target Snapshot is constructed.
- All trees including page 1 must be single leaves with covered spans,
  complete numbered cells, payload header bytes at least 2, and no
  freeblocks, fragments or overflow. No reserved tails, freelist or
  auto-vacuum. Only the selected rowid leaf fails order. Its keys
  must be distinct and at least one adjacent pair must be inverted.
- The same declarations select **target** assemblies for every owner
  and secondary. Existing count and row producers must finish on all
  of them. A limit, unsupported record, failed index projection or
  producer disagreement gives a stop, even if SQLite could return
  a physical row at a small cap. There is no partial logical result.

The schedule is inherited from the checked plan. It assumes a fresh
main schema with at most three user tables, ordinary names and the
existing canonical declarations. Catalog positions decrease within the
owner list and within each owner's explicit indexes. Clustered primary
storage has one slot. Automatic indexes, clustered secondaries, table
filters and other connection histories are outside this interface.
A caller with only the damaged file still lacks a constructor for
checked roles over a forest **without** a Snapshot.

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
a single inversion and 101 inversions in one row. It compares exact
strings and issue counts for both modes at limits 0–9, default and
unlimited. For unlimited, the shell uses 2147483647, sufficient on
these finite cases. Counts are inferred from physical lines and
logical rows on these fixtures. The proofs concern the Lean model.
They do not establish SQLite equivalence or arbitrary damaged-file
continuation. Extending to interior pages would require ordered
child visits with inherited signed bounds, coverage outcomes and
complete per-root counts before reusing the logical producers.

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
