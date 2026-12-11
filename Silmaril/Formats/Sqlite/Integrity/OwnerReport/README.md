# Scheduling logical integrity diagnostics by owner

[OwnerReport](Defs.lean) is an opt-in consumer of a physically checked
[WholeImage snapshot](../WholeImage/Defs.lean). It supports a mixture of
the existing canonical STRICT rowid declarations and the existing
[clustered declaration](../../Schema/Clustered/README.md). It supplies
no SQL parser, physical reader or authorization for replay or writes.

## From witnesses to an observation

1. Call `WholeImage.read file limits` on closed, immutable main bytes.
   The caller excludes hot journals and concurrent changes. The snapshot
   carries the original forest, strict ownership and conditional map evidence.
2. Supply `os : List (Owner s)` in proposed scan order. Each position is
   a zero-based index into `s.forest.objects`. For a rowid table, supply
   its existing [LeafCatalog binding](../../Schema/LeafCatalog/Defs.lean)
   and ordered positions with [Resolved.Index](../Resolved/Defs.lean)
   witnesses. For an index-family primary table, supply candidate
   `Schema.Clustered.Names`. Every slot looks up its assembly in s.
3. `certify s os` checks three independent obligations and returns a
   `Plan s` or a declaration, coverage or schedule stop.
   - The complete declaration, root and storage family must match the
     original cell. A rowid secondary must match its exact catalog row,
     checked metadata and owner's declaration, columns and alias. A
     clustered owner must pass names validation and complete equality
     with the existing `Names.record` at the signed root. This includes
     the SQL, both owner fields and the specified key. There is no
     second slot for the primary root.
   - The positions must be a permutation of every rooted object in
     the forest. Roots are distinct including page 1. Names are ordinary
     and distinct under case folding. A partial owner list cannot pass.
   - For a fresh main schema with at most three user tables, owners
     must have decreasing catalog positions. Explicit indexes must
     follow their owner in the catalog and run in decreasing position
     on that owner. The physical forest stays in catalog order.
4. `inspect plan` returns `Except Stop (List Groups)` with separate
   uncapped count and row lists in owner order. `check plan p budget`
   returns `Except Stop Report.View`. `run file limits supply p budget`
   combines reading and a caller-supplied plan constructor. No constructor
   is called on a failed read. A declaration, projection, producer or
   agreement failure anywhere stops the whole observation.

The three role checks live in `select catalog owners`. Its
`Selection` is indexed by complete decoded catalog cells, roots and
families. `select_exact` identifies the proposed list on success.
`certify` specializes these checks to `catalogOf s`. A `Plan s`
and the strict logical entry points still require the original
Snapshot. The separate [leaf observer](../LeafOrder/README.md)
reuses `select` on independently assembled, rejected bytes.

The low-level `produce` and group functions alone do not certify a plan.
There is no general mixed-catalog resolver. A consumer starting with only
bytes still needs a checked source of per-position candidates. The
existing clustered `bind` requires a singleton forest. Checking supplied
names here reuses its exact rendering and never manufactures that binding.

## Scope of the schedule

On [SQLite 3.54.1][pin] the catalog loads in rowid order. The
[table hash][order] initially prepends the user tables ahead of
sqlite_master. Explicit ordinary and UNIQUE links [prepend][links] on
their own owner. The fourth table triggers a possible hash resize.
This plan refuses it. Extending order would require lifting the
existing allocation-dependent traversal to owner positions. Neither
root-number sorting nor declaration order alone specifies the expanded
schedule. Automatic links, clustered secondaries, views, noncanonical
DDL, different collations/directions, table filters and connection
history are outside this plan.

- Rowid storage uses [projectTable](../WholeImage/Report.lean),
  `Resolved.schemaOf`, [Report.countIssues and rowIssues](../Report/Run.lean)
  and the independent WholeImage quick/full predicates for that owner.
  Unsupported index order or representation remains a producer stop.
- Clustered storage uses [Diagnostic.record? and trace](../Clustered/Diagnostic/Defs.lean)
  on every original entry, including interior records. The primary tree
  supplies its own count. A raw NULL primary term yields column
  diagnostics and can yield an earlier full order diagnostic. The
  original strict typed projection and its failure are unchanged.

The [pragma][phases] runs the physical check, then all index counts,
then all row loops. `trace` concatenates **all count groups before
all row groups**. `Report.observe` projects the mode before applying
one cap. The total counts atomic issues. SQL text is rendered later
with `View.rows`. A failed physical read cannot yield this trace.
SQLite can pack multiple physical errors into one SQL row and can
stop before later errors. No such continuation or prefix is inferred
from a failed read.

## Checked laws

See [Thms.lean](Thms.lean).

- `certify_iff`, `slot_read`, `Plan.bindings`, `Plan.disjoint`,
  `Plan.load_order` and `selected` preserve the original cell/tree
  pairs and all selected secondary pairs.
- `inspected` relates each group to its producer at the same position.
  `singleton`, `primary_check`, `rowid_singleton` and `rowid_checked`
  relate the schedule to the existing single-owner reports.
- `group_tags`, `phases` and `finite_phases` identify both phases.
  After all counts, only the remaining atomic budget is available for
  projected row issues. There are no physical issues in these groups.
- `all_clean` equates a completed empty observation with mode-specific
  cleanliness of every group. `run_recover` derives both modes and
  budgets from unlimited full, preserving stops. `recap` and
  `unlimited_refines` preserve totals and prefixes within one mode.
  Zero selects the default 100. These are logical observation laws.

## Reproduce

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.OwnerReport.Thms sqlite-owner-report-regression
python3 -I tests/formats/sqlite-owner-report/check.py
```

The [tests][tests] check both orders of two owners with a secondary,
clean and damaged, at [six fixed hashes][hashes]. When the clustered
owner runs first, limit 1 still returns the other owner's count error.
At limit 2 full shows clustered order and quick shows NULL. The reversed
rowid leaf stops at layout. The separate leaf observer checks two
physical atoms in one SQL row. Other tests cover singleton reports,
three owners, interleaved explicit links, a 116-issue full trace and
witness/producer refusals. The largest signed SQLite limit covers every
error only on these finite controls. The proofs do not assert universal
equivalence to the binary.

[pin]: https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76
[order]: ../WholeImage/TableOrder.lean
[links]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L131346-L131377
[phases]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147065-L147220
[tests]: ../../../../../tests/formats/sqlite-owner-report/check.py
[hashes]: ../../../../../tests/formats/sqlite-owner-report/fixtures.sha256
