# SQLite VACUUM INTO on immutable snapshots

`sqlite_vacuum_lean` rebuilds admitted files in Lean. SQLite is used only
by the regression suite. This tool has no SQL connection or pager. Use a
valid, closed source and an exclusively controlled destination directory.

```sh
lake build --wfail sqlite_vacuum_lean +Silmaril.Formats.Sqlite.Vacuum.Thms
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
| Statement | Defaults to main, resolves attached names, skips temp, evaluates INTO as text | Plain paths only |
| Connection | Requires autocommit and no other active statements. DDL replay can require registered functions, modules and collations | No DDL replay or environment checks |
| In-place | Rebuilds through a transaction on the source. Unindexed implicit rowids can change | Refused |
| INTO | Reads a consistent snapshot. Accepts absent or empty targets. Output sync depends on pager settings | Immutable rollback snapshot only, no locking or durable sync |
| WAL | Reads committed frames. In-place retains page size | WAL headers and sidecars refused |

| Format boundary | Executable contract |
| --- | --- |
| Header | Same page size and encoding, format 4, no reserve, no pointer maps or trailing pages. Schema cookie increments modulo 2^32 |
| Catalog | Rowid tables including sequence and statistics, views, triggers. Rewrite only rooted objects' root fields. Rootless virtual tables and index trees are refused |
| Rowid trees | Shared cursor, signed rowids and raw record bytes. Balanced interior levels up to depth 20. Shared local payload formula and linked overflow for tables and catalog |
| Ownership | Shared freelist scanner and ownership classifier cover the catalog, trees, overflow and free pages. Rebuild omits free pages |
| Empty source | Previously populated empty catalog supported. Zero-byte and uninitialized format sentinels refused |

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
