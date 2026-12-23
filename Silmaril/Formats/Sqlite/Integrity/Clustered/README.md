# Integrity of one clustered STRICT table

[Integrity.Clustered](Defs.lean) is opt-in. It consumes the
[checked declaration](../../Schema/Clustered/README.md) for one table of
this shape. The identifiers may vary within the binding's rules.

```sql
CREATE TABLE "t"("a" INTEGER, "v" INT, "b" INT, PRIMARY KEY("b", "a")) STRICT, WITHOUT ROWID
```

## Using the verdict

- Given `s : WholeImage.Snapshot file limits` and
  `b : Schema.Clustered.Binding s`, call `Integrity.Clustered.check b .full .unlimited`.
  The result type is `Except Integrity.Clustered.Stop Report.View`. Only
  `.ok ⟨[], 0⟩` is a pass. [check_pass_iff](Thms.lean) identifies this with
  `Valid b .full`. Given `b.rows? = some rows`, `full_iff` identifies it
  with `OrderedKeys rows ∧ UniqueKeys rows` at **any** budget.
- If the consumer already has those rows and that equality, `check_projected`
  allows direct use of `Report.observe p budget (trace b.names.owner rows)`.
  No other reader or supplied column mapping is needed.
- From bytes, use `Integrity.Clustered.run file p budget limits`.
  `check_eq_run` requires `WholeImage.read file limits = .ok s` and
  `Schema.Clustered.bind s = .ok b`. `pass_iff` exposes both successes
  and `Valid b p`. For two images, bind each against its own snapshot.
  Passing both says nothing about equality of their rows or payloads.

[Snapshot.parsed, owned and mapped](../WholeImage/Thms.lean) apply to the
same forest, with auto-vacuum enabled for the last fact. The caller must
supply a closed main image without a hot journal or concurrent changes.
[Binding.catalog and rows_iff](../../Schema/Clustered/Thms.lean) tie the
sole page-1 cell, exact declaration and root to the original assembly and
every projected entry. The binding uses
[PrimaryIndex.Projection](../WithoutRowid/PrimaryIndex/Defs.lean) on
Wire entries in traversal order, including interior records. The signed
key is (b,a). The physical tail v is the second declared column and can
be NULL. The rowid-oriented [WholeImage.issues](../WholeImage/Report.lean)
takes different table data. This adapter adds only the missing primary-key
comparison and its [Report.Issue](../Report/Defs.lean) constructor.

## Schedule and limits

In [SQLite 3.54.1][source], the [root and count phases][roots] use the
primary tree as the table. Its count is compared to itself. The
[full row loop][order] requires a strict increase over the preceding key
and advances the saved key even after an error. It [skips the primary tree][skip]
in the secondary-index lookup loop. With no other objects and successful
projection, the remaining column checks hold by construction.

- `trace_at` and `trace_schedule` give exactly one full-only
  `primaryOrder owner k` per failing adjacent pair, in strictly increasing
  one-based ordinals of the second row. Equal and decreasing keys have
  the same SQL message. A separated duplicate need not produce a separate
  uniqueness diagnostic. `trace_empty` still entails global uniqueness
  and nondecreasing order. Ordinals are additional information absent
  from SQLite's messages.
- `quick_empty` applies only to the projected trace. Both modes require
  the whole physical read and typed projection to succeed. Full pass
  implies quick pass at any budget. The duplicate fixture refutes the converse.
- The traversal recurses on a shorter key list. `trace_bound` bounds the
  number of issues by the assembly length minus one, floored at zero.
  `run_recover` projects the complete full trace before limiting it.
  For fixed bytes, reader limits and mode, `limited_eq_cap`,
  `unlimited_refines` and `recap` preserve the total and take an ordered
  prefix. Zero selects the default of 100. Unlimited removes only the
  diagnostic cap. Resource exhaustion remains a physical stop.

## Where SQLite can return rows and the adapter stops

[WholeImage.read](../WholeImage/Defs.lean) returns the first physical
failure without a snapshot. The adapter preserves its reason as
`.physical`, including layout, ownership, pointer-map and reader limits.
It cannot construct a SQLite b-tree diagnostic batch from that failure.
An unsupported declaration gives `.declaration`. Decode, width, storage
class or NULL key failures give `.projection` for the entire stream.
No budget turns a stop into a partial report or pass.

The smallest NULL control changes a single key term on a one-row leaf.
SQLite emits `NULL value in t.a` or `NULL value in t.b` in both modes.
When the second row's b becomes NULL, full emits the order error first
and the [NULL diagnostic][null] second. At limit 1, quick reports the NULL
and full reports the order error. All three controls stop at projection
here. Supporting those reports would require a checked representation of
invalid terms and their positions, including SQLite's previous-key NULL
sentinel. This adapter leaves the shared projection intact.

## Reproduce

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.Clustered.Thms sqlite-clustered-report-regression
python3 -I tests/formats/sqlite-clustered-report/check.py
```

The [regression][tests] checks the pinned shell and library hashes, source
ID and [image hashes][pins]. It compares exact ordered SQL rows, primary
root vectors and declared records on completed cases. Totals, truncation
and ordinals are checked independently. The largest signed SQLite limit
covers every failure in these finite fixtures. SQLite has no corresponding
unlimited pragma argument.

The 480-row stock images have three levels. The NONE source has 30 interior
records across the tree rooted at page 2. The INCREMENTAL copy and detached INTO
image have 28 interior records each with table root 3. Changing one interior
payload leaves both modes clean. Changing either key term exercises order
or duplicate errors across subtree boundaries. A descending stock stream
with the declaration changed to ascending yields 479 full issues, testing
the default and saturation boundaries. Additional controls cover signed
extremes, empty input, NULL keys, a fragment-count mismatch, a wrong root
pointer-map entry, an unsupported key and a secondary index.

These comparisons establish finite agreement only. The proofs concern
the specified reader, binding and trace. There is no new CLI, VACUUM,
generation, replay or live-write path.

[source]: https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76
[roots]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147071-L147142
[order]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147158-L147226
[skip]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147379-L147389
[null]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147296-L147301
[tests]: ../../../../../tests/formats/sqlite-clustered-report/check.py
[pins]: ../../../../../tests/formats/sqlite-clustered-report/fixtures.sha256
