# Dense implicit rowids during in-place VACUUM

[DenseRowid.replay](Defs.lean) checks a specific renumbering of one
unindexed STRICT table. It returns a different candidate type from
[exact replay](../ResolvedPlan/README.md). Neither calls the other.
There is no generator, live admission, pager or publication path here.

Obtain the source with `ResolvedPlan.verify source [] limits`. Call
`DenseRowid.replay before output [] none` only for an in-place request.
Any supplied INTO destination, including an empty string, is refused.
The caller supplies the resolved intent and closed, immutable, sidecar-free
snapshots. The bytes cannot establish how they were produced.

Both snapshots require independent reads, schema bindings and empty
unlimited full reports. On each image the complete bound plan must contain
one table with one INT column and no rowid alias. Its raw projection
must contain one table and no other objects. Missing index metadata
cannot make an indexed table eligible. Require rollback format,
auto-vacuum NONE, zero reserve and unchanged valid page size.

## Preservation

In increasing signed source-key order, the output keys must be exactly
1 through the row count, up to 2⁶³−1. Compare the mathematical signed
values without wrapping. At each rank the entire record payload must
match. This includes duplicate occurrences. Empty input requires empty
output. The [theorems](Thms.lean) establish length, order, position and
uniqueness of the row sequence.

Only the table contents in the observation can differ. Catalog rowid,
kind, name, owner, SQL, encoding, application ID, user version and cache
size remain exact. As in exact replay, physical roots may relocate.
`transition_iff` ties the remaining header requirements to
`InPlace.Transition`. `Candidate.exact_iff` characterizes the overlap
with that transition. Both candidates require unchanged declarations.

For the same decoded field a nonalias column read is independent of
the hidden key. A lookup at the old rowid may lose its match or select
a different row. A declared column named rowid can shadow that name
while _rowid_ still exposes the changed key. No general SQL equivalence
or layout equality follows. Reader and schema fidelity remain premises.

## Reference and tests

SQLite [permits rowid changes](https://www.sqlite.org/lang_vacuum.html)
and documents [aliases and shadowing](https://www.sqlite.org/rowidtable.html).
The [3.54.1 transfer path](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L142685-L142778)
uses new keys for an unindexed table without an alias during in-place
VACUUM. It retains keys for an alias, an indexed owner or INTO. This
rule makes no prediction about other builds or transfer paths.

Run `make check CHECK_TARGETS=sqlite_vacuum_lean` or use the
[pinned shell](../../../../../tests/formats/sqlite-vacuum/run.sh).

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Vacuum.DenseRowid.Thms
python3 -I tests/formats/sqlite-vacuum/resolved_plan.py "$shell"
```

Stock in-place controls cover a single negative key, duplicates and
NULL, a shadowed rowid and an empty table. Six independently clean
edits test changed bytes, a sparse key, reordered values, a lost
duplicate, a changed alias and changed index rowid suffixes. Other
controls retain the catalog gap, schema, geometry and INTO refusals.
