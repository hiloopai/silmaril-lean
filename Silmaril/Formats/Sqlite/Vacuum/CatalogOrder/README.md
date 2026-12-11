# Catalog order in pure VACUUM replay

[CatalogOrder.replay](Defs.lean) checks one fixed in-place request on
two closed images. It takes a [verified source](../ResolvedPlan/Defs.lean),
output bytes, fresh output index metadata and the actual INTO intent.
It refuses INTO. Use it only for NONE → INCREMENTAL with no resize,
512-byte pages, zero reserve and rollback read/write versions. Both
images must pass the same physical verifier, binding and unlimited full
check. The caller supplies the request and observations. The bytes cannot
authenticate their provenance or establish the connection's PRAGMA state.

## Scope

Both catalogs have signed keys 1–7 in order. The canonical STRICT
table shapes and explicit indexes are as follows. Names can vary.
Column positions in this table start at zero.

| Column types | Alias | Index columns |
|---|---|---|
| INTEGER, INT, INTEGER | 0 | UNIQUE (1, 2) and ordinary (2) |
| INT, REAL | none | ordinary (0) |
| TEXT, ANY, BLOB | none | none |
| INT | none | none |

No declared NOT NULL columns or other objects are admitted. The
[binder](../../Integrity/Resolved/Defs.lean) requires exact DDL,
ascending BINARY integer terms and a current witness for each index.
The [full check](../../Integrity/WholeImage/Report.lean) retains the
fresh main schema and successful first hash resize premises.

SQLite 3.54.1 [executes table DDL followed by one index scan][scans].
The latter includes both ordinary and UNIQUE indexes. VACUUM
[clears reverse order][flags]. Neither SELECT has ORDER BY.
Within-group stability depends on the observed [forward scan][forward]
of signed schema keys. Dense target ranks assume one insertion per
object in an empty catalog. The relation checks the resulting order.
It does not prove SQLite chooses this plan or numbering in general.

## What a candidate establishes

[Theorems](Thms.lean) refer to the two independently bound snapshots.

* Profile.binding connects each slot's signed key, declaration,
  owner columns, root and complete contents to the corresponding
  cell and assembly. Plan.index_owner identifies the current table
  on that same image. The raw observation and root lists must match
  these slots without truncation. Snapshot.owned applies to both
  images. Candidate.mapped establishes target pointer-map agreement
  with its own forward claims.
* Profile.increasing and Candidate.projections, keys and position
  describe the bijection. In target order, pairs lists source tables
  then source indexes, each in increasing signed source-key order.
  Target key is position plus one. Each pair exposes both roots.
  keyMap gives signed key pairs and lookup returns the slot at a key.
* Candidate.position, raw_at and interpretation give exact kind,
  name, owner, SQL, typed definition, columns and ordered user or
  index records at corresponding positions. User rowids, raw payloads
  and index suffixes are unchanged. WholePlan.contents retains index
  records on interior pages and excludes table separators. Reader and
  interpretation fidelity remain premises.
* Headers preserves encoding, user version, application ID and cache
  size. Candidate.transition_iff retains every original size, reserve,
  schema cookie, change counter, version-valid-for and freelist
  obligation. Exact replay also compares ordered declarations.

Catalog-key lookup can change. The interleaved fixture maps source
keys 1–7 to 1,2,3,5,6,7,4. Fixed key 4 changes from tz to w.
Including rootpage, all seven catalog rows change. No equality of
finite diagnostics or physical layouts follows. This API has no
generator or live caller and does not compose catalog gaps with
user-row renumbering.

## Regression

Run from the repository root. The suite builds the pinned SQLite
shell and only writes temporary images.

```sh
lake build --wfail sqlite_vacuum_lean +Silmaril.Formats.Sqlite.Vacuum.Thms +Silmaril.Formats.Sqlite.Vacuum.InPlace.Thms
tests/formats/sqlite-vacuum/run.sh
```

[Fixtures and hashes](../../../../../tests/formats/sqlite-vacuum/resolved_plan.py)
and [checks](../../../../../tests/formats/sqlite-vacuum/ResolvedPlan.lean)
cover the interleaved and tables-first stock results. Exact replay
still refuses the former and passes the latter. The native interleaved
result passes exact replay and fails the opt-in comparison. Swapping
same-owner indexes, indexes on different owners, or tables yields
three clean stock images. Each passes from its own source and fails
from the original, despite matching headers and identities as a
multiset. Other controls exercise changed data, user key and suffixes,
stale metadata, a gap, wrong counters or mode, INTO and index damage.

[scans]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L162466-L162495
[flags]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L162365-L162375
[forward]: ../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L167301-L167320
