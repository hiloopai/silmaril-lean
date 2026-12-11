# SQLite VACUUM INTO on immutable snapshots

`sqlite_vacuum_lean` rebuilds admitted files in Lean. SQLite is used only
by the regression suite. This tool has no SQL connection or pager. Use a
valid, closed source and an exclusively controlled destination directory.

```sh
lake build --wfail sqlite_vacuum_lean +Silmaril.Formats.Sqlite.Vacuum.Thms +Silmaril.Formats.Sqlite.Vacuum.InPlace.Thms
tests/formats/sqlite-vacuum/run.sh
.lake/build/bin/sqlite_vacuum_lean check source.db
.lake/build/bin/sqlite_vacuum_lean into source.db compact.db
```

An existing empty regular file with one link requires
`into --allow-empty-existing SOURCE DEST`. Nonempty outputs, URI names
and sidecars are refused. The driver rechecks emptiness through the opened
handle. It provides neither exclusion against other processes nor recovery
after interrupted writes. `check` tests input admission only.

## Reference and coverage

The [pinned amalgamation](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
is SQLite 3.54.1, source ID
`2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`.
See `sqlite3Vacuum`, `sqlite3RunVacuum` and `xferOptimization`.

| SQL or environment boundary | SQLite behavior | Native scope |
| --- | --- | --- |
| Statement | Defaults to main, resolves attached names, skips temp, evaluates INTO as text | One statement on named snapshots, plain paths only |
| Connection | Requires autocommit and no other active statements. DDL replay can require registered functions, modules and collations | No DDL replay or environment checks |
| In-place | Rebuilds through a transaction on the source. Unindexed implicit rowids can change | Refused |
| INTO | Reads a consistent snapshot. Accepts absent or empty targets. Output sync depends on pager settings | Immutable rollback snapshot only, no locking or durable sync |
| WAL | Reads committed frames. In-place retains page size | Ordinary paths refuse WAL headers and sidecars. Detached capture adapter below |

| Format boundary | Executable contract |
| --- | --- |
| Header | Same encoding, format 4 or empty catalog sentinel. Only zero-filled reserved tails. No pointer maps or trailing pages. Schema cookie increments modulo 2^32 |
| Catalog | Rowid tables including sequence and statistics, views, triggers. Rewrite only rooted objects' root fields. Nullable index SQL is preserved. Rootless virtual declarations are retained alongside their ordinary shadow tables |
| Rowid trees | Shared cursor, signed rowids and raw record bytes. Balanced interior levels up to depth 20. Shared local payload formula and linked overflow for tables and catalog |
| Index trees | Shared whole-tree assembly, ordered records including interior payloads, WITHOUT ROWID primary trees and secondary indexes. Limits per tree include depth 20, 1,048,576 pages and 64 MiB per payload |
| Ownership | Shared freelist scanner and ownership classifier cover the catalog, trees, overflow and free pages. Rebuild omits free pages |
| Empty source | Zero bytes model an uninitialized 4096-byte database. Format 0 requires an empty catalog |

## Evidence and limits

`Vacuum.compactInto_roundTrip` relates the actual input and returned bytes.
Both decode successfully and have equal `Supported.observation`. Each catalog
entry includes its name, kind, table name, SQL, catalog rowid and optional
tree contents. Physical page numbers are excluded. Encoding, user version,
application ID and default cache size are included. Ordinary record bytes
remain opaque after structural record parsing. This preserves short records,
embedded NUL, non-Unicode text and binary64 payloads without transcoding.

Detected layout and ownership errors prevent publication. The theorem gives
no completeness guarantee on valid inputs or equivalence to SQL execution.
DDL validity, index consistency, minimal size, producer version, counters,
exact file layout, secure erasure and crash safety are outside the claim.

The regression suite builds the pinned shell with `SQLITE_THREADSAFE=1`.
It compares typed content, DDL, metadata and integrity, and exercises
refusals, free-page removal, long and spilled catalog records, signed
separators, schema-cookie wrap, UTF-16, views, triggers and subsequent
AUTOINCREMENT inserts. Page-count and root comparisons apply only to
individual fixtures.

[SQL VACUUM](https://sqlite.org/lang_vacuum.html) ·
[File format](https://sqlite.org/fileformat.html) ·
[Page size](https://sqlite.org/pragma.html#pragma_page_size) ·
[Auto-vacuum](https://sqlite.org/pragma.html#pragma_auto_vacuum)

The writer reserves page one and one root per stored tree in catalog
order before allocating descendants or overflow pages. Rootless entries
consume no page. This ordering is a native layout choice.
`Vacuum.pageAddress_noMaps` proves that ordinary allocation preserves
order and avoids the pending-byte page. If crossed, that page is
zero-filled. The address tests sample pointer-map and lock boundaries
for every supported size and reserve, including a displaced map.
These tests use allocation windows and a short overflow chain. They
do not exercise a full gigabyte image or enable pointer-map output.

Index construction promotes an existing record at each page boundary.
Its left subtree finishes the previous page. The record and any overflow
pointer move up together. The readback check compares the complete
in-order record sequence, including multiplicity. This relies on valid
input order. It neither evaluates expressions nor repairs stale indexes.
Tests include forced index reads, composite descending primary keys,
NOCASE, partial and expression indexes, spilled interior records, a
cycle refusal and writes to the rebuilt tables.

`into --page-size N --reserve R SOURCE DEST` requests output geometry.
Omitted options inherit the input values. N must be a power of two
from 512 through 65536. R ranges from 0 through 255. For N of 512
and R above 32 the actual size becomes 1024, following
`sqlite3BtreeSetPageSize`. Tree layout and spill use the usable size.
Nonzero input tails are refused because extensions may store metadata there.
These options do not implement URI parsing or connection PRAGMA state.

## SQL on named snapshots

```sh
.lake/build/bin/sqlite_vacuum_lean sql main.db --attach aux other.db \
    --bind compact.db 'VACUUM aux INTO ?1;'
```

The driver reuses the session's comment handling, framing and name
parser. It consumes exactly one statement. The filename may be a
single-quoted string, text bound to `?1`, or a concatenation of those
terms. Names resolve case-insensitively. Omission selects main. Temp
is a no-op, even with an unbound parameter. As in SQLite, SQL INTO
admits an empty existing file. It still applies the driver's alias and
sidecar restrictions to every supplied path.

The caller supplies the names of closed snapshots. There is no live
ATTACH, active transaction, SQL expression evaluator, DDL replay or
pager on this path. A batch is refused before any output is opened.
Plain VACUUM on a persistent schema is refused.

A second pinned build enables FTS5, R-tree and STAT4. Tests compare DDL,
statistics samples, full-text matches and bounding-box queries. They
also run extension integrity commands and write through both modules.
The Lean operation copies storage. It does not load modules, validate
arbitrary virtual tables or account for state held outside the database.

## Offline WAL captures

`into-wal LOG [INTO options] BASE DEST` accepts two detached, immutable
copies. The caller must establish that they belong to one consistent
checkpoint and WAL generation. Use distinct ordinary filenames away
from live files and sidecars. Copying a running database without
synchronizing the capture does not establish this precondition.

The adapter uses `Wal.recover` and `Wal.Snapshot.image?` at the last
valid commit. It excludes uncommitted frames and stale tails, checks
geometry and normalizes the journal bytes on a private copy. Damaged
headers are refused even where SQLite may ignore the log. The existing
INTO theorem applies to the normalized bytes. It does not establish
capture provenance, live read marks or WAL-index and checkpoint behavior.
Tests compare with SQLite opening separate copies of four
[stock WAL captures](../../Silmaril/Formats/Sqlite/Wal/Fixtures/data/README.md).

## Checked in-place candidate

`Vacuum.InPlace.prepare interp source` constructs replacement bytes in
memory for the narrow profile of `Integrity.Integrated.check .full`.
The caller must supply a faithful SQL interpretation. Invalid input and
unsupported input have separate failures. Both stop the operation.
`Candidate.spec` gives the integrated full specification for both byte
strings and successful decodes related by `Transition`. The relation
preserves content and geometry, increments the schema cookie and file
change counter modulo 2^32, matches the validity counter and empties
the freelist. It retains implicit rowids even where SQLite may renumber.

The candidate is narrower than snapshot INTO. For example, the integrated
checker withholds a verdict on indexes, freelists and overflow. The test
uses its two-table stock fixture and compares with plain SQLite VACUUM
on a disposable copy. No command publishes this candidate in place.

## Candidates from the whole-image checker

[WholePlan.prepare](../../Silmaril/Formats/Sqlite/Vacuum/WholePlan/Defs.lean)
is an additive pure API for ordinary rollback images. It takes a trusted
`Integrity.Report.Schema`, source bytes and per-tree limits. Each
`Verified` carries the successful scan of its actual bytes, an exact
`WholeImage.run schema file .full .unlimited limits = .ok ⟨[], 0⟩`
and a successful projection from that same scan. The projection binds
each raw catalog row to its interpreted declaration, family and current
root. It retains in-order raw contents without a second tree walk.
`Verified.logical` uses the shared full predicate. `Candidate.preserved`
separately requires `InPlace.Transition` across the decoded projections.
A moved root is permitted. A changed row, even with two clean integrity
reports, is refused. Stops and nonempty reports retain their types.

The [checker scope](../../Silmaril/Formats/Sqlite/Integrity/WholeImage/README.md)
includes restricted ascending integer/NULL indexes and spilled payloads.
The supplied DDL interpretation, names and constraint semantics are trusted.
This API has no command or file publisher. Its scratch regression compares
the candidate with pinned SQLite in-place VACUUM and exercises a stale
index, a changed valid payload, an unknown declaration and a resource stop.

[WholePlan.prepareMode](../../Silmaril/Formats/Sqlite/Vacuum/WholePlan/Maps.lean)
also takes a resolved NONE, FULL or INCREMENTAL destination mode.
An optional `pageSize?` requests a new rollback page size using the
same validation as INTO. The reserve remains unchanged. With the
default size, `ModeCandidate.preserved` still has the original
`InPlace.Transition` type. The writer fills reverse references from the
canonical reader's forward edges and ordered overflow chains. Both
full scans and the transition are still required. The output mode is
checked separately. The ordinary APIs and CLI keep their existing gates.
The tests compare all nine mode pairs with stock SQLite on reserved
pages, including an empty freelist and later writes, and cover a
one-page empty result and roots on both sides of a second map page.
Five additional comparisons resize indexed images in both directions,
including 65536-byte pages and a 512-byte request raised to 1024
to accommodate the reserve. These tests compare the final state and omit the
connection's intermediate transactions when setting pragmas.

## Top-level snapshot VM

[Snapshot.run](../../Silmaril/Formats/Sqlite/Vdbe/Snapshot/Defs.lean)
takes standalone, closed main-database bytes and starts from fresh VM state.
The caller must exclude live transactions, concurrent writers and pending
journal/WAL recovery. Only named instructions in the canonical layouts run.
Init jumps to the final Goto, which jumps to slot 1. Optional String8 writes
register 1. Vacuum requires P1 = 0 and P2 = 0 for plain or 1 for INTO.
Other Vacuum operands must be empty/zero. The ordinary decoder and executor
handle all surrounding instructions, including Halt 0. Ordinary read-only
execution has no Vacuum instruction.

Both forms require the full integrated check and only tables with an in-range
rowid alias. The caller's trusted interpretation of the exact catalog SQL must
faithfully describe the supported schema and refuse unmodeled features.
Only a genuine [INTEGER PRIMARY KEY alias](https://sqlite.org/lang_createtable.html#rowids_and_the_integer_primary_key)
qualifies. INT PRIMARY KEY, inline INTEGER PRIMARY KEY DESC, composite keys
and WITHOUT ROWID do not qualify. There is no SQL parser or proof of this
interpretation. The restriction avoids modeling implicit rowid renumbering.

Success carries the halted state, decoded source admission and either an
InPlace.prepare candidate or a default compactInto result tagged with the
nonempty, NUL-free text read from the register. The filename is opaque.
[Effect.checked and Effect.preserved](../../Silmaril/Formats/Sqlite/Vdbe/Snapshot/Thms.lean)
give full checks on both byte strings and equal decoded observations
(catalog identities and SQL, tree contents and selected header metadata).
No path resolution, destination admission, publication, durability, nested
bytecode replay or native SQLite equivalence is claimed.

```sh
lake --wfail build +Silmaril.Formats.Sqlite.Vdbe.Snapshot.Thms +Silmaril.Formats.Sqlite.Vdbe.Thms
lake env lean -DwarningAsError=true --run tests/formats/sqlite-vacuum/Snapshot.lean
```
