# Replaying one gap in sqlite_schema rowids

[CatalogRowid.replay](Defs.lean) checks an in-place result with exactly
one missing positive key in the source catalog. It returns a separate
candidate. [Exact replay](../ResolvedPlan/README.md), user-row replay
and the generator are unchanged. There is no live caller.

Verify the source with `ResolvedPlan.verify source input limits`. Supply
the output bytes, their own index observations and the resolved INTO
destination to `CatalogRowid.replay before output observations into?`.
Only `none` is eligible. The caller supplies the actual intent and closed,
immutable, sidecar-free images. Metadata provenance and the fidelity of
the shared readers and schema interpretation remain assumptions.

Each side independently requires a complete bound snapshot and an empty
unlimited full report. The entire catalog is one canonical STRICT rowid
table with one INT column and no alias, optionally followed by one
explicit nonunique ascending BINARY index on that column. Both headers
must use rollback format, auto-vacuum NONE, zero reserve and the same
valid page size.

## Signed keys and physical roots

| Source catalog keys | Target catalog keys | Objects in order |
|---|---|---|
| 2 | 1 | table |
| 2, 3 | 1, 2 | table, index |
| 1, 3 | 1, 2 | table, index |

`Candidate.keyMap` pairs the actual signed keys by position. The
[proofs](Thms.lean) tie them to schema cells and show that map lookup
returns the one-based target rank. Each entry retains every other field
in the observation, including its name, kind, owner, SQL and ordered
raw contents. User rowids, record bytes and complete index records
including rowid suffixes stay exact. Declarations and observation
metadata are unchanged. `transition_iff` ties the remaining header
conditions to the exact in-place transition.

`Candidate.rootMap` independently pairs the old and new roots in the
same order. The roots are distinct on each side and match the assembled
trees. The bound index owners correspond under this map. No root is
inferred from a catalog key. Both maps cover their complete input and
output lists.

Catalog keys and roots are observable. In the second case, a lookup at
key 2 can return a table before VACUUM and an index afterwards. In the
first case it loses its match. This rule cannot certify unchanged
catalog queries, user-key renumbering, reordered objects or INTO.

## Evidence

The [pinned SQLite transfer](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L162466-L162495)
recreates rooted tables and indexes in separate phases. These controls
establish no general SQLite numbering, order or byte-layout guarantee.
The negative target [1,3] passes full integrity and has the same index
metadata as stock [1,2]. It fails the key check. Other controls retain
user contents, binding, profile and geometry refusals.

Run `make check CHECK_TARGETS=sqlite_vacuum_lean` or build the
[pinned shell](../../../../../tests/formats/sqlite-vacuum/run.sh) and run

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Vacuum.CatalogRowid.Thms
python3 -I tests/formats/sqlite-vacuum/resolved_plan.py "$shell"
```
