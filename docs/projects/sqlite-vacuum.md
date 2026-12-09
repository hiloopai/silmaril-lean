# SQLite VACUUM INTO and bounded in-place slice

This page records the first native Lean SQLite `VACUUM` executable slice:
`VACUUM INTO` plus a bounded in-place variant that reuses the landed native file
publication protocol. It is a small file-format rebuild, not a general SQLite
runtime or a wrapper around the SQLite library.

## Upstream contract checked for this slice

The repository pin is SQLite 3.54.1 (`SQLITE_VERSION_NUMBER = 3054001`) from
`corpus/sqlite/upstream/sqlite-amalgamation-3540100`; the pinned amalgamation
source ID is `2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`.
Differential tests compile `shell.c` and `sqlite3.c` from that directory and use
that executable only as an oracle.

SQLite documents the grammar as `VACUUM schema-name INTO filename` and describes
`VACUUM` as rebuilding the database file and repacking it into minimal disk
space. `VACUUM INTO` leaves the original database unchanged and writes the
vacuumed database to the `INTO` filename. The `INTO` target must not previously
exist, or must be an empty file; a non-empty existing target is an error. URI
filenames are admitted by SQLite only when URI filename handling is enabled by
build/start/open options. A `VACUUM` may change ROWIDs of tables without an
explicit `INTEGER PRIMARY KEY`, fails with open transactions, and in-place
`VACUUM` has write-lock constraints not shared by `VACUUM INTO`. SQLite also
states that `VACUUM INTO` is transactional as a consistent snapshot, but an
unplanned shutdown can leave the generated output incomplete or corrupt.

Page and auto-vacuum behavior checked from the official PRAGMA docs:

- `PRAGMA page_size` must be a power of two between 512 and 65536. Setting it is
  remembered for database creation or for the next `VACUUM` on the same
  connection while not in WAL mode; in WAL mode `VACUUM` cannot change page size.
- `PRAGMA auto_vacuum` `NONE` leaves deleted pages on the freelist until
  `VACUUM`; `FULL`/`INCREMENTAL` require pointer-map information. Changing from
  `NONE` to an auto-vacuum mode after tables exist requires `VACUUM`; changing
  back to `NONE` also requires `VACUUM`.
- `PRAGMA journal_mode` distinguishes rollback modes from WAL. This first native
  slice admits only a clean rollback-mode main database image and refuses WAL
  headers or sidecars.

References: [VACUUM](https://www.sqlite.org/lang_vacuum.html),
[PRAGMA page_size](https://www.sqlite.org/pragma.html#pragma_page_size),
[PRAGMA auto_vacuum](https://www.sqlite.org/pragma.html#pragma_auto_vacuum),
[PRAGMA journal_mode](https://www.sqlite.org/pragma.html#pragma_journal_mode),
[URI filenames](https://www.sqlite.org/uri.html).

## Lean modules and executable

Early handoff / ownership:

- CLI: `tools/sqlite-vacuum-lean/SqliteVacuumLean.lean`, target
  `sqlite_vacuum_lean`.
- Pure rebuild and verification boundary:
  `Silmaril/Formats/Sqlite/Vacuum/Defs.lean`.
- Proof hook: `Silmaril/Formats/Sqlite/Vacuum/Thms.lean` exposes
  `compactInto_verified`, which states that any successful `compactInto` result
  has equal source and output supported observations. The executable returns
  bytes only after re-decoding the rebuilt image and checking that equality.
- Dependencies: existing SQLite `File`, `Varint`, and `Record` decoders. For
  in-place publication the CLI reuses the landed native file-session boundary in
  `SqliteCreate.Session.SnapshotFile`; the pure VACUUM module remains separate.
  The executable does not link or call SQLite; SQLite is used only by
  `tests/formats/sqlite-vacuum/run.sh` as a differential oracle compiled from
  the pinned amalgamation.

## CLI supported and refused options

The CLI modes are intentionally separate:

```text
sqlite_vacuum_lean into [--allow-empty-existing] SOURCE DEST
sqlite_vacuum_lean check SOURCE
sqlite_vacuum_lean in-place SOURCE
```

Supported:

- `sqlite_vacuum_lean into SOURCE DEST` for a new destination.
- `sqlite_vacuum_lean into --allow-empty-existing SOURCE DEST` for SQLite's
  empty-existing `INTO` case, made explicit.
- `sqlite_vacuum_lean check SOURCE` to run the same source admission without
  publishing.
- `sqlite_vacuum_lean in-place SOURCE` for the bounded source-replacement path
  described below.

Refused:

- schema names / attached databases (`VACUUM aux`), because this CLI has one
  main database file argument;
- SQLite URI filenames (`file:...`) and VFS/query options;
- non-empty `INTO` destinations and source/destination aliases;
- existing empty destinations unless `--allow-empty-existing` is supplied;
- existing `INTO` destinations that are symlinks or have more than one hardlink;
- WAL or sidecar state; the input must be a clean rollback-mode snapshot;
- unsupported database profiles listed in the admitted-slice section below.

`in-place` has a single source path and no destination path. It is admitted only
through `SqliteSession.SnapshotFile.connect`: Linux only; no `..`, colon,
embedded NUL, staging suffix or sidecar suffix in the path; parent directories
must be directories without symbolic links; the database path itself must not
be a symlink; and the database must be a regular one-link file with a
packed-profile size. Publication writes `SOURCE.sqlite-lean-stage` with
`writeNew`, flushes it, reads the staged image back, rechecks that the source's
exact bytes and mtime still match the opened baseline, then renames the staged
image over the source. The command reports success only after that publication
call returns. This is an owner-only stale-file guard and replace protocol, not a
lock, concurrent-writer protocol, fsync/directory-sync contract, or
crash-recovery guarantee. The replacement creates a new inode through the stage
file and does not preserve the old file's mode bits, owner, group, xattrs or ACLs;
the stage file is set to user read/write before rename.

## Admitted database slice

A source database is admitted only when all of the following hold:

- main database file only; no `schema-name`, `ATTACH`, temp schema, URI VFS, or
  concurrent connection model;
- clean rollback-mode header (`readVersion = writeVersion = 1`) and no
  `-journal`, `-wal`, or `-shm` sidecars;
- no auto-vacuum pointer maps, no reserved page bytes, no trailing physical
  pages, UTF-8 text encoding, schema format 4;
- rollback-mode freelist trunks and leaves are accepted only when the parsed
  freelist ownership/accounting is valid and, together with the admitted table
  roots, accounts for every non-schema page exactly once;
- page size is whatever the parsed file header admits, but every b-tree in the
  supported observation is a single table-leaf page with no overflow;
- `sqlite_schema` contains only ordinary table rows; no indexes, views,
  triggers, virtual tables, system tables, or `WITHOUT ROWID` tables;
- table-leaf cells decode as UTF-8 records using the existing record decoder,
  have non-overlapping local payloads, and appear in strictly increasing rowid
  order.

Within this slice the rebuild packs each admitted table leaf from decoded rowid
and payload bytes, drops all admitted freelist pages, and remaps table roots to
the dense sequence `2..N`. The schema rows are re-encoded with the remapped root
pages. It preserves explicit rowids, table names, SQL text, decoded storage
classes and table observations at the normalized boundary checked by
`Supported.observation`. It does not claim byte equality with SQLite output. On
a no-freelist input, any changed bytes demonstrate page-layout/free-space
repacking inside the same page count, not file-page-count compaction; file page
count decreases only when admitted freelist pages are present and dropped.

## Explicit gaps

The implementation refuses rather than silently falling back for:

- crash-durable replacement, locking and concurrent-writer publication;
- malformed freelists or files where roots plus freelist pages do not account for
  every non-schema page exactly once;
- interior b-trees, overflow chains, indexes and index key order;
- WAL snapshots, hot-journal recovery, locking/concurrency, open transactions,
  attached schemas, temp objects or VFS/URI behavior;
- PRAGMA-driven page-size or auto-vacuum transitions;
- arbitrary SQL compatibility or behavior of implicit rowids beyond the stated
  rowid observation in the admitted table-leaf slice.

## Regression

`tests/formats/sqlite-vacuum/run.sh` creates only temporary synthetic fixtures.
It incorporates the companion SQLite 3.54.1 audit at `b8e2e01a`: in-place
upstream `VACUUM` was observed to compact while preserving rows, upstream
`VACUUM INTO` left source bytes unchanged, produced a clean target, and refused
an existing non-empty target. The Lean regression keeps those observations at a
logical boundary and checks:

- `check` and `into` on an admitted rollback-mode fixture;
- source preservation by SHA-256 before/after `into`, with both hashes recorded
  in the regression scratch report;
- source logical observation preservation before/after `into`;
- logical differential observations against pinned SQLite 3.54.1 `VACUUM INTO`
  (`integrity_check`, `page_size`, `page_count`, `auto_vacuum`,
  `freelist_count`, schema rows, and typed/quoted table rows), compared to both
  the original source observation and the Lean target for the no-freelist case;
- a genuine freelist compaction fixture (`DROP TABLE` leaves a free page): Lean
  `INTO` and pinned SQLite `VACUUM INTO` must agree on rows/schema,
  `page_count`, and `freelist_count`, and the Lean output must reduce page count
  and clear the freelist;
- executable in-place VACUUM on source copies, including before/after hashes,
  observed compaction, and logical comparison against pinned SQLite in-place
  `VACUUM`, including the freelist compaction fixture;
- refusal of non-empty overwrite, empty-existing without the explicit flag,
  symlink/hardlink empty destinations, direct and symlink source/destination
  aliases, missing in-place sources, indexed sources, malformed freelist
  accounting, auto-vacuum databases, and source sidecars;
- in-place failure/no-mutation cases for sidecars, unsupported indexed input,
  final-path symlink source, hardlinked source peer, and preexisting stage file;
- the explicit empty-existing destination path with `--allow-empty-existing`.
