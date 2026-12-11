# SQLite VACUUM INTO compaction slice

This page records the first native Lean SQLite `VACUUM INTO` executable slice.
It is a small file-format rebuild, not a general SQLite runtime or a wrapper
around the SQLite library. In-place VACUUM is intentionally out of this first
public deliverable and the CLI refuses it.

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

## Module seam

- Byte semantics/admission: `Silmaril/Formats/Sqlite/Vacuum/Admission.lean`.
  Shared errors, admitted source/result carriers, byte helpers and compact-root
  naming live here.
- Read/interpret: `Silmaril/Formats/Sqlite/Vacuum/Read.lean`. This uses the
  existing SQLite file, rowid-table cursor, record and freelist codecs to parse
  the source, classify supported schema rows and check page ownership through
  the shared ownership classifier.
- Rowid writer gap filled for this slice:
  `Silmaril/Formats/Sqlite/BTree/Rowid/Write/Defs.lean` writes compact local
  rowid-table leaves, or a single table-interior root over compact leaves.
- Pure rebuild/planning: `Silmaril/Formats/Sqlite/Vacuum/Rebuild.lean`. This
  drops admitted free pages, remaps roots, re-encodes schema rows and lays out
  compact rowid-table b-trees within the writer's admitted depth.
- Verification seam: `Silmaril/Formats/Sqlite/Vacuum/Defs.lean`. `compactInto`
  decodes the source, rebuilds bytes, re-decodes output and returns only when
  the normalized logical observation is unchanged.
- IO/INTO publication: `tools/sqlite-vacuum-lean/SqliteVacuumLean.lean`. The
  executable reads the source, refuses unsupported destinations, calls the pure
  seam and writes a new or explicitly empty destination. It does not link or call
  SQLite.

The proof hook `Silmaril/Formats/Sqlite/Vacuum/Thms.lean` exposes
`compactInto_verified`, which states that any successful `compactInto` result
has equal source and output supported observations.

## CLI supported and refused options

Supported:

```text
sqlite_vacuum_lean into SOURCE DEST
sqlite_vacuum_lean into --allow-empty-existing SOURCE DEST
sqlite_vacuum_lean check SOURCE
```

Explicitly refused:

```text
sqlite_vacuum_lean in-place SOURCE
```

Other refused SQLite options/profiles:

- schema names / attached databases (`VACUUM aux`), because this CLI has one
  main database file argument;
- SQLite URI filenames (`file:...`) and VFS/query options;
- non-empty `INTO` destinations and source/destination aliases;
- existing empty destinations unless `--allow-empty-existing` is supplied;
- existing `INTO` destinations that are symlinks or have more than one hardlink;
- WAL or sidecar state; the input must be a clean rollback-mode snapshot;
- unsupported database profiles listed in the coverage matrix below.

## Current expansion and coverage matrix

The frozen first public slice is rollback-mode freelist compaction for leaf-only
ordinary-table schemas. The stacked widenings add ordinary multi-page rowid
table input, compact one-interior-root output, and rowid-table overflow-chain
rewriting, still `INTO` only:

| Area | Current support | Refusal / next expansion |
| --- | --- | --- |
| Source file mode | Main database file, rollback header (`readVersion = writeVersion = 1`), no sidecars | WAL, hot journals, attached/temp schemas, URI/VFS |
| Freelist | Parses trunks/leaves with existing `File.freelist?`; rowid-table claims + freelist pages must account for every page exactly once via the shared ownership classifier; free pages are omitted from output | malformed count/range/cycles/duplicates/overlap/unaccounted pages fail closed |
| Schema | Ordinary `table` rows only; `sqlite_schema` is scanned as a rowid table and schema rows are re-encoded with planned root pages | indexes, views, triggers, virtual/system tables |
| Table storage | Ordinary rowid table b-trees scanned by the shared rowid cursor; raw record payloads are preserved; compact output is one leaf or one table-interior root over leaves with overflow chains encoded by `Integrity.Overflow` split rules | output requiring deeper-than-one interior levels |
| Row model | Decoded records and storage classes preserved at the supported observation boundary; explicit rowids preserved | WITHOUT ROWID, arbitrary implicit-rowid semantics beyond observed rowids |
| Page options | Existing header page size is reused; freelist/page counts compacted | page-size transitions, auto-vacuum pointer-map modes |
| Publication | `INTO` new file or explicit empty-existing file; no silent overwrite | in-place publication saved separately, not in first deliverable |

## Admitted database slice

A source database is admitted only when all of the following hold:

- main database file only; no `schema-name`, `ATTACH`, temp schema, URI VFS, or
  concurrent connection model;
- clean rollback-mode header (`readVersion = writeVersion = 1`) and no
  `-journal`, `-wal`, or `-shm` sidecars;
- no auto-vacuum pointer maps, no reserved page bytes, no trailing physical
  pages, UTF-8 text encoding, schema format 4;
- rollback-mode freelist trunks and leaves are accepted only when the parsed
  freelist ownership/accounting is valid and, together with admitted rowid-table
  page claims, accounts for every page exactly once;
- page size is whatever the parsed file header admits; rowid payloads may be
  local or spilled to overflow chains read by the shared cursor;
- `sqlite_schema` contains only ordinary table rows, or is the empty catalog of
  a previously populated rollback database whose now-free pages are accounted for
  by the freelist; no indexes, views, triggers, virtual tables, system tables,
  or `WITHOUT ROWID` tables;
- rowid-table records decode as UTF-8 records through the existing record
  decoder and appear in strictly increasing rowid order.

Within this slice the rebuild packs each admitted rowid table from decoded rowid
and payload bytes, drops all admitted freelist pages, and remaps table roots to
a compact planned page allocation starting at page 2. Multi-page tables and a
multi-page `sqlite_schema` may use interior roots, so root pages are compact but
not claimed to be byte-for-byte or rootpage-identical to SQLite's allocator. The
schema rows are re-encoded with the remapped root pages using the source page's
local payload limit. It preserves exact raw record payload bytes from the cursor
traversal for user table cells, explicit rowids, table names, SQL text, decoded
storage classes and table observations at the normalized boundary checked by
`Supported.observation`. This is a logical comparison, not upstream physical
metadata parity. The schema cookie increments modulo 2^32. Root placement,
page counts, schema rowids, counters and file bytes can differ from SQLite.
Repacking can also reclaim space within and across partially filled pages.

## Explicit gaps

The implementation refuses rather than silently falling back for:

- in-place publication;
- zero-byte SQLite empty databases and newly initialized schemaless databases;
  support for empty sources is planned as a separate profile widening alongside
  larger-file support;
- crash-durable replacement, locking and concurrent-writer publication;
- malformed freelists or files where rowid-table claims plus freelist pages do
  not account for every page exactly once;
- output rowid tables requiring deeper-than-one interior levels, indexes and
  index key order;
- WAL snapshots, hot-journal recovery, open transactions, attached schemas, temp
  objects or VFS/URI behavior;
- PRAGMA-driven page-size or auto-vacuum transitions;
- arbitrary SQL compatibility or behavior of implicit rowids beyond the stated
  explicit rowid observation in the admitted rowid-table slice.

## Larger/full-support map

These are planned widenings, not claims made by the current executable:

- **Indexes:** read index b-trees with the shared index/interior readers, carry
  index ownership claims, rebuild index pages with a reusable index writer, and
  compare logical index/table consistency separately from physical page layout.
- **WITHOUT ROWID:** model primary-index tables as index b-trees with table
  payload semantics; add a writer for those b-trees before admitting them at
  runtime.
- **Overflow:** current rowid-table overflow support uses the landed rowid
  cursor/overflow reader and a reusable overflow writer for table-leaf payloads.
  Remaining overflow work is to share chain-claim APIs with the read-only
  whole-tree/ownership stack and to add index/WITHOUT ROWID overflow writers.
- **Page sizes and encodings:** the current writer reuses the source page size
  and admits UTF-8 only. Wider support needs UTF-16 record/schema comparison and
  explicit page-size transition policy for `VACUUM`.
- **Auto-vacuum:** pointer-map pages and largest-root rules need ownership plus
  pointer-map entry validation and a writer that regenerates pointer maps.
- **Logical metadata:** schema cookies, change counters, version-valid fields,
  application/user versions, and sqlite version fields are physical metadata
  policy. They are intentionally separated from the current logical row/schema
  rebuild check.
- **SQLite rowid policy:** current comparison preserves explicit rowids observed
  in rowid-table cells. Broader compatibility must specify when SQLite may
  change ROWIDs for tables without `INTEGER PRIMARY KEY` and how that is exposed
  at the logical boundary.

## Regression

`tests/formats/sqlite-vacuum/run.sh` creates only temporary synthetic fixtures.
It incorporates the companion SQLite 3.54.1 audit at `b8e2e01a`: upstream
`VACUUM INTO` left source bytes unchanged, produced a clean target, and refused
an existing non-empty target. The Lean regression keeps those observations at a
logical boundary and checks:

- `check` and `into` on an admitted rollback-mode no-freelist fixture;
- source preservation by SHA-256 before/after `into`, with both hashes recorded
  in the regression scratch report;
- source logical observation preservation before/after `into`;
- logical differential observations against pinned SQLite 3.54.1 `VACUUM INTO`
  (`integrity_check`, `page_size`, `page_count`, `auto_vacuum`,
  `freelist_count`, schema rows, and typed/quoted table rows), compared to both
  the original source observation and the Lean target for the no-freelist case;
- an ordinary multi-page rowid table fixture: the source has more than one table
  page, Lean `INTO` rebuilds it through the shared rowid reader/writer path, and
  pinned SQLite `VACUUM INTO` agrees on the logical/page-count observation;
- signed boundary rowids (`minInt64`, negative, zero and `maxInt64`) survive the
  read/rebuild path and match pinned SQLite at the logical boundary;
- a 40-table fixture forces `sqlite_schema` to become a multi-page rowid tree;
  the regression compares schema type/name/table/SQL and page counts without
  claiming native rootpage identity;
- a 4096-byte-page fixture with schema SQL text longer than 978 bytes checks the
  schema writer uses the actual page-local payload limit rather than the legacy
  512-byte helper cap;
- a genuine freelist compaction fixture (`DROP TABLE` leaves a free page): Lean
  `INTO` and pinned SQLite `VACUUM INTO` must agree on rows/schema,
  `page_count`, and `freelist_count`, and the Lean output must reduce page count
  and clear the freelist;
- an overflow-chain rowid fixture with a root remap and real freelist: BLOB rows
  cover one exact overflow-content page, partial final overflow pages and
  multiple overflow pages; Lean `INTO` and pinned SQLite `VACUUM INTO` agree on
  `integrity_check`, schema/root mapping, page/freelist counts and typed BLOB
  queries;
- a previously populated empty catalog (`CREATE TABLE` then `DROP TABLE`) is
  supported and compacted, distinct from refused zero-byte and newly initialized
  schemaless sources;
- refusal of zero-byte and newly initialized schemaless sources, non-empty
  overwrite, empty-existing without the explicit flag, symlink/hardlink empty
  destinations, direct and symlink source/destination aliases, unsupported
  in-place mode, indexed sources, malformed freelist accounting, auto-vacuum
  databases, and source sidecars;
- no-mutation checks for unsupported indexed and sidecar source failures;
- the explicit empty-existing destination path with `--allow-empty-existing`.

Use an immutable input and an exclusively controlled destination directory.
The driver checks for sidecars and rechecks emptiness on an opened handle.
It does not provide a pager transaction, exclude path races, or guarantee
a complete destination after an I/O failure.
