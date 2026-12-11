# Detached clustered VACUUM INTO

This pure API checks a proposed **fresh destination** for one
[canonical STRICT WITHOUT ROWID table](../Clustered/README.md). The
request must specify INTO, INCREMENTAL and 1024-byte pages without a
reserve override. The source must be NONE with 512-byte pages. Both
images have zero reserve, catalog key 1 and rollback headers. The sole
root moves 2 → 3. No SQL or CLI route calls this API.

## Contract

Use [Detached.prepare](Defs.lean) with immutable post-PRAGMA source
bytes, reader limits and the effective request. To replay supplied
output, call `Clustered.verify` on the source and `Detached.replay`
on its result, the proposed bytes and the same request.

- [compactInto](../Defs.lean) uses `decodeSupported` and
  `encodeSupported`. Their mapped-image refusals remain in place.
  The detached builder uses the same underlying [framePlan](../Rebuild.lean).
  It shares [checked geometry](../Resize/Defs.lean), target allocation
  and [map population](../Resize/Prepare.lean) with in-place resize.
  Only the final stamped bytes can pass as a candidate. Its type carries
  the construction equations and successful replay of those exact bytes.
- [ImageTransition](../InPlace/Defs.lean) preserves ordered observations,
  encoding, cache size, user version, application ID and reserve. It
  checks the resolved size, schema cookie increment modulo 2³², matching
  counter pair and empty output freelist. Fresh INTO requires counter 1
  and writer version 3054001. In-place still advances the source counter.
- Both images use independent whole-file reads, catalog bindings,
  ownership partitions, validated slot counts and empty unlimited
  clustered full checks. Both sides have ordered unique signed keys.
  Replay preserves complete ordered entry bytes, names and declared rows,
  including records that move between interior and leaf pages. The
  destination has largest root 3, root parent zero and map agreement
  with independently recovered forward edges. [Resize.frame](../Resize/Thms.lean)
  applies separately to each image's byte length and pending-byte page.
- [Candidate.sameFrame](Thms.lean) proves that both successful native
  builders on the same source and options finish the same mapped image.
  `Replay.inPlace_iff` shows when the resized in-place image relation
  also holds. The source counter must advance to 1. The header cannot
  authenticate the operation or destination.

## Reference and controls

In [SQLite 3.54.1](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c),
PRAGMAs set pending connection settings (145914–145929, 146115–146161).
VACUUM attaches the output, checks its size and resolves any URI reserve
override. INTO opens a read transaction on main and applies the requested
size and mode to the output (162395–162463). Only in-place copies back
and resets main's geometry. Both copy the schema cookie plus one and
preserve the selected metadata (162520–162566). The pager increments
the writing file's counter, mirrors it and stamps the SQLite version
(62097–62111). Counter 1 is the bounded fresh-file case.

The [regression](../../../../../tests/formats/sqlite-vacuum/clustered.py)
runs the following on a disposable DELETE-mode source and uses in-place
VACUUM on an identical copy. Queries and a file capture on the same
connection after both PRAGMAs still observed 512 and NONE. Source bytes
before the PRAGMAs, immediately before INTO and after INTO all matched.

```sql
PRAGMA auto_vacuum=INCREMENTAL;
PRAGMA page_size=1024;
VACUUM main INTO 'fresh.db';
```

| Image | Size | Mode | Pages / free | Cookie | Counter / valid-for | Root |
| --- | ---: | --- | --- | ---: | --- | ---: |
| Source before and after INTO | 512 | NONE | 33 / 4 | 3 | 5 / 5 | 2 |
| In-place | 1024 | INCREMENTAL | 15 / 0 | 4 | 6 / 6 | 3 |
| Fresh INTO | 1024 | INCREMENTAL | 15 / 0 | 4 | 1 / 1 | 3 |

Both engines preserved 480 records and passed direct catalog, typed
SELECT and quick/full checks. Within each engine only bytes 27 and 95
differed between the two operations. Lean and SQLite packed records
differently. A source with only its writer marker changed to 3054000
produced the same destination within each engine.

Clean changed interior payload, writer version and in-place counters
failed detached replay. Other controls cover missing INTO, wrong mode,
omitted size, wrong parent and the existing unmapped compactInto output.
The [driver](../../../../../tests/formats/sqlite-vacuum/Detached.lean)
generates from the source before any stock output exists.

```sh
lake build --wfail Silmaril.Formats.Sqlite.Vacuum.Detached.Thms Silmaril.Formats.Sqlite.Vacuum.Thms sqlite_vacuum_lean
bash tests/formats/sqlite-vacuum/run.sh
```

## Boundary with the host

The pathname is opaque. The caller owes the actual settings and a
consistent immutable source. A future host contract must resolve the
destination and URI, enforce existence and alias rules without races,
secure a consistent read and destination locks, and specify short writes,
sync, cleanup, failure reporting and durability. The pure API grants no
publication authority. Source immutability on disk is finite stock
evidence. The proofs rely on reader and projection fidelity and do not
establish general PRAGMA, pager or error parity.
