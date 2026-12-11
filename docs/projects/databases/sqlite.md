# SQLite in Lean: entrypoint and layer map

See [native VACUUM INTO](../sqlite-vacuum.md) for the standalone snapshot CLI and its admission limits.

This page is the starting point for the SQLite formalizations in `silmaril-lean`.
Rather than one monolithic database engine, the repository contains several
independently checked layers—relational values and catalogs, query institutions,
bounded SQL compilation and VM execution, file/B-tree/integrity/WAL formats,
abstract VFS and backend models, the upstream Lemon grammar, extensions, and
native x86-64/ELF verification slices. Each layer has its own value carrier,
observation boundary, and explicit limits.

See also [query-family coverage matrix](sqlite-query-coverage.md) for a
concrete audit of which SQL statement families, VDBE opcodes, and expression
forms are supported on main, with exact gaps, test anchors, and the planned
component skeleton.

## Quick start: which module to import

| Goal | Public import | Guide |
| --- | --- | --- |
| SQL storage values, subtypes/pointers, write affinity, checked schemas/tables/catalogs, point-read executor | `Silmaril.Semantics.SQLite.Relational.All` | [Track D overview](sqlite-track-d/README.md) · [D1](sqlite-relational-d1.md) · [D2](sqlite-relational-d2.md) · [D3](sqlite-track-d/statement-executor.md) |
| Relational point-read semantics bridged to Track A Pager/VFS reads | `Silmaril.Machine.SQLite.Relational.All` | [D4 read bridge](sqlite-track-d/read-bridge.md) |
| Query-institution satisfaction over checked SQLite snapshots | `Silmaril.Logic.RelationalQuery.SQLite.Thms` | [Query institutions](relational-query-institutions.md) |
| Upstream architecture figure and all four bounded component groups (Core, Compiler, Backend, Accessories) | `Silmaril.Machine.SQLite.Architecture.All` | [Architecture](sqlite-track-e/architecture.md) · [Track E coverage](sqlite-track-e/coverage-v1.md) · [Point-read compiler](sqlite-point-select.md) · [Backend](sqlite-backend-components.md) |
| Database file header, varints, raw and decoded records, table leaves, checked write profile | `Silmaril.Formats.Sqlite.File.Thms`, `Record.Thms`, `Varint.Thms`, `TableLeaf.Thms` | [File and record readers](sqlite-file-format.md) · [3.54.1 coverage](sqlite-coverage-3-54-1.md) |
| `PRAGMA quick_check` / `integrity_check` models (leaves, interior, overflow, ownership, trees, integrated) | `Silmaril.Formats.Sqlite.Integrity.Check.Thms`, `Integrated.Thms` | [Integrity slice](../../../Silmaril/Formats/Sqlite/Integrity/README.md) |
| Standalone WAL format/recovery, `ATTACH`/`DETACH`, crash-atomic commit, POSIX rollback locking | `Silmaril.Formats.Sqlite.{Wal,Attach,Commit,Locking}.Thms` | [WAL](../../../Silmaril/Formats/Sqlite/Wal/README.md) · [Attach](../../../Silmaril/Formats/Sqlite/Attach/README.md) · [Commit](../../../Silmaril/Formats/Sqlite/Commit/README.md) · [Locking](../../../Silmaril/Formats/Sqlite/Locking/README.md) |
| Typed tables over numbered page arrays with read/write trace framing | `Silmaril.Formats.Sqlite.PageDatabase.Thms` | [Page database](sqlite-page-database.md) |
| Upstream SQLite Lemon grammar, LR(0)/FIRST/lookahead/action tables, push parser, transaction syntax | `Silmaril.Formats.Sqlite.Grammar.Lemon.Defs`, `Sql.Transactions.Lemon.Defs` | [SQLite Lemon parser](sqlite-lemon.md) |
| Abstract read-only and read-write VFS contracts and container traces | `Silmaril.Machine.SqliteVfs.Thms`, `Silmaril.Containers.SqliteVfs.Thms` | [Abstract VFS](sqlite-vfs.md) |
| Read-only virtual tables (`xBestIndex`, cursor lifecycle, omit/ordering hints) | `Silmaril.Formats.Sqlite.VirtualTable.Thms`, `Backed.Thms` | [Virtual tables](sqlite-virtual-tables.md) |
| Ordered result interchange with Arrow IPC, Parquet, CSV/TSV | `Silmaril.Formats.Sqlite.ResultInterop.Thms` | [Ordered results](sqlite-ordered-result-interop.md) |
| Extensions: date/time, Geopoly, R-Tree, Z-order | `Silmaril.Formats.Sqlite.{DateTime,Geopoly,Zorder}.Thms`, `Silmaril.Machine.SQLite.Spatial.RTree.Thms` | [DateTime](sqlite-datetime.md) · [Geopoly](../../formats/sqlite-geopoly.md) · [Spatial](sqlite-spatial.md) · [R-Tree](sqlite-rtree.md) · [Z-order](sqlite-zorder.md) |
| Fixed-table Lean shell CLI (`create`, `schema`, `query`) | `Silmaril.Formats.Sqlite.Shell.Defs`, `Silmaril.Cli.Spec.LeanSqliteShell.Thms` | [SQLite shell](sqlite-shell.md) |

## Checked examples

The excerpts below are taken from checked modules in the repository. Run the
`lake build --wfail` command under each section to verify them locally.

### 1. Storage values, NaN normalization, and write affinity (Track D1)

`Silmaril.Semantics.SQLite.Relational.Value.Thms` defines `SqlValue`,
`StorageClass`, `Value P`, and `ValueObject`. `Affinity.Thms` models SQLite's
declared-type affinity rules and STRICT vs ordinary column writes
([Value examples](../../../Silmaril/Semantics/SQLite/Relational/Value/Examples.lean),
[Affinity examples](../../../Silmaril/Semantics/SQLite/Relational/Affinity/Examples.lean)):

```lean
import Silmaril.Semantics.SQLite.Relational.Value.Thms
import Silmaril.Semantics.SQLite.Relational.Affinity.Thms

open Silmaril.SQLite.Relational

-- IEEE NaN double bits normalize to SQL NULL; signed zeros stay distinct.
example : (SqlValue.ofRealBits 0x7ff8000000000001) = .null := by decide
example : SqlValue.ofRealBits 0 ≠ SqlValue.ofRealBits 0x8000000000000000 := by decide

-- TEXT and BLOB with identical bytes are distinct values.
example : SqlValue.text (.utf8 "a") ≠ .blob "a".toUTF8 := by decide

-- Ordinary ANY has NUMERIC affinity, while STRICT ANY preserves input verbatim.
private def padded : SqlValue := .text (.utf8 "000123")
example : ColumnType.apply (.strict .any) padded = .ok padded := rfl
example : Affinity.numeric.apply (.text (.utf8 "\t+000123\r\n")) = .ok (.integer 123) := rfl
example : ColumnType.apply (.strict .integer) (SqlValue.ofRealBits 0x3ff8000000000000) =
    .error (.datatype .integer .real) := rfl
```

```sh
lake build --wfail +Silmaril.Semantics.SQLite.Relational.Value.Examples \
  +Silmaril.Semantics.SQLite.Relational.Affinity.Examples
```

### 2. Checked schemas, rows, catalogs, and point-read queries (Track D2–D3 & Query Institutions)

`Silmaril.Semantics.SQLite.Relational.Catalog.Thms` and `Schema.SqlValue` build
checked tables (`TableSchema`, `TableRow`, `CheckedTable`, `PackedDatabase`,
`Snapshot`). `Silmaril.Logic.RelationalQuery.SQLite.Thms` lifts an admitted
rowid point read (`PointRead`) into `DatabaseQuery.eval`
([Catalog examples](../../../Silmaril/Semantics/SQLite/Relational/Catalog/SqlValueExamples.lean),
[Query checks](../../../Silmaril/Logic/RelationalQuery/SQLite/Checks.lean)):

```lean
import Silmaril.Logic.RelationalQuery.SQLite.Thms

open Silmaril.Relational
open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.CatalogExecutor

private def semantics : TableSemantics SqlValue Affinity Unit where
  evalGenerated _ _ := none
  evalCheck _ _ := none
  keyEqual _ _ a b := decide (a = b)
  foreignEqual _ _ a b := decide (a = b)

private def schema : TableSchema Affinity Unit where
  mode := .dynamic
  width := 1
  column _ := ⟨"value", .dynamic none .blob, none, false⟩
  uniqueNames := fun {_ _} _ => Subsingleton.elim _ _
  organization := .rowid none
  generation _ := none
  suppliedExists := ⟨0, rfl⟩
  inputsSupplied := by simp
  primaryKeySupplied := by simp
  organizationKey := trivial

private def row (key : Int64) (value : SqlValue) : TableRow ValueModel.sqlValue schema :=
  TableRow.ofCells key (fun _ => ⟨value, rfl⟩)

private def table : CheckedTable ValueModel.sqlValue semantics schema :=
  ⟨[row 7 .null, row 9 (.integer 0)], by decide⟩
```

In [`Silmaril/Logic/RelationalQuery/SQLite/Checks.lean`](../../../Silmaril/Logic/RelationalQuery/SQLite/Checks.lean),
wrapping `table` in a `Connection` and a `PointRead` lets `DatabaseQuery.eval`
distinguish a present `NULL` cell (rowid `7`), an absent row (rowid `8`), and a
present integer cell (rowid `9`), and `PointRead.sat_iff_denote` equates
institution satisfaction with the Track D3 reference executor `CatalogExecutor.denote`.

```sh
lake build --wfail +Silmaril.Semantics.SQLite.Relational.Checks \
  +Silmaril.Semantics.SQLite.Relational.Catalog.SqlValueExamples \
  +Silmaril.Logic.RelationalQuery.SQLite.Checks
```

### 3. Storage bridge and numbered-page tables (Track D4 & PageDatabase)

- **Relational-to-Pager/VFS bridge**: `Silmaril.Machine.SQLite.Relational.All`
  exposes `Bridge.execute_corresponds` (relating a single bound point read to
  Track A's handled Pager/VFS execution and open VFS trace `Read.Adapter.Observes`)
  and `Bridge.execute_cold_warm` (showing that an admitted cold-then-warm
  same-leaf pair produces the exact `CatalogExecutor.execute` result on
  `Bridge.forgetStorage db` alongside a valid completed VFS exchange). See the
  consumer proofs in [`Silmaril/Machine/SQLite/Relational/Checks.lean`](../../../Silmaril/Machine/SQLite/Relational/Checks.lean).
- **Numbered-page tables**: `Silmaril.Formats.Sqlite.PageDatabase.Thms` pairs a
  relational positional schema with a B-tree over a fixed-size `Page.UndefArray`
  and proves `Database.replays_frame` (writes outside a database's footprint
  preserve its representation). See [`Silmaril/Formats/Sqlite/PageDatabase/Checks.lean`](../../../Silmaril/Formats/Sqlite/PageDatabase/Checks.lean).

```sh
lake build --wfail +Silmaril.Machine.SQLite.Relational.Checks \
  +Silmaril.Formats.Sqlite.PageDatabase.Checks
```

### 4. Executable shell CLI and file-format compatibility checks

[`sqlite_lean session :memory:`](sqlite-shell.md#in-memory-sql-sessions)
runs a script against one empty database with multiple typed tables. The
session discards its state at exit. File commands use a separate fixed profile.

For a concrete end-to-end Lean executable over a fixed two-page 512-byte
`STRICT` table (`sample(id INTEGER PRIMARY KEY, amount INTEGER NOT NULL)`):

```sh
lake build --wfail sqlite_lean
.lake/build/bin/sqlite_lean create sample.sqlite -- -7 100 4 -91
.lake/build/bin/sqlite_lean schema sample.sqlite
.lake/build/bin/sqlite_lean query sample.sqlite \
  'SELECT id, amount FROM sample ORDER BY id LIMIT 3;'
```

## Candid map of layers and differences

Because different verification tasks need different levels of detail, the
repository intentionally maintains separate models across layers. Do not assume
two SQLite modules share a value type, SQL AST, or upstream source pin without
checking the tables below.

### Value carriers

| Carrier | Module | Key differences |
| --- | --- | --- |
| `Silmaril.SQLite.Relational.SqlValue`, `StorageClass`, `Value P`, `ValueObject` | [`Semantics/SQLite/Relational/Value/Defs.lean`](../../../Silmaril/Semantics/SQLite/Relational/Value/Defs.lean) | Non-NaN `Real` (NaN maps to `.null` via `ofRealBits`), encoding-tagged `Text` (`utf8`/`utf16le`/`utf16be` + raw `ByteArray`, keeping embedded NULs and ill-formed code units), optional `UInt8` subtype and opaque tagged pointer `P` in `Value P`. Used by Tracks D1–D4, `Logic.RelationalQuery.SQLite`, `Formats.Sqlite.ResultInterop`, and (`StorageClass` only) `Silmaril.Elf.Sqlelf`. |
| `Silmaril.Formats.Sqlite.Value` | [`Formats/Sqlite/Defs.lean`](../../../Silmaril/Formats/Sqlite/Defs.lean) | Raw `UInt64` bits for `real` (NaN representable), decoded Lean `String` for `text` (no encoding tag), `Bytes` for `blob`. Used by decoded records (`Record`), `TableLeaf`, `Vdbe`, and `Machine.SQLite.VirtualMachine`. Bridged to `SqlValue` via `Bridge.transferCell` (which rejects NaN as a typed error and re-encodes `String` as UTF-8). |
| `Silmaril.Formats.Sqlite.Record.RawValue` | [`Formats/Sqlite/Record/Raw/Defs.lean`](../../../Silmaril/Formats/Sqlite/Record/Raw/Defs.lean) | Pre-Unicode serial-type projection: keeps exact raw bytes for `text` and `blob` separately so malformed UTF-8/UTF-16 text can be distinguished from BLOBs before `RawValue.toValue?` decodes text. |
| `Int64`-only virtual-table cells | [`Formats/Sqlite/VirtualTable/Defs.lean`](../../../Silmaril/Formats/Sqlite/VirtualTable/Defs.lean) | Signed 64-bit integers only at the column and rowid boundary; independent of both `SqlValue` and `Formats.Sqlite.Value`. |

### Parsers and SQL ASTs

| Layer | Modules | Fragment and upstream pin |
| --- | --- | --- |
| Full upstream Lemon grammar & push parser | [`Formats/Sqlite/Grammar/Lemon/`](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Defs.lean), [`Formats/Sqlite/Sql/Transactions/Lemon/`](../../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Defs.lean), [`Machine/SQLite/Parser/Lemon/`](../../../Silmaril/Machine/SQLite/Parser/Lemon/Defs.lean) | Upstream `src/parse.y` (pinned to SQLite commit `1e4e45df2465b56feeccc75f413be502768f95a9`, **independent** of the 3.54.1 amalgamation), checked LR(0)/FIRST/lookahead/action tables, packed runtime tables, fixed-depth push parser, transaction syntax algebra, and x86-64 SysV runtime layout. |
| Point-read SQL compiler | `Silmaril.Machine.SQLite.{Tokenizer,Parser,CodeGenerator,CommandProcessor}` | Narrow ASCII fragment `SELECT column FROM table WHERE rowid = ?1 [;]` (unquoted case-folded identifiers), lowered to a 6-instruction `VirtualMachine.pointProgram` and connected to Track D3/D4. |
| Fixed-table shell parser | [`Formats/Sqlite/Shell/Defs.lean`](../../../Silmaril/Formats/Sqlite/Shell/Defs.lean) | `SELECT (* \| col \| col, col) FROM sample [WHERE id = <i64>] [ORDER BY id [ASC\|DESC]] [LIMIT n [OFFSET n]] [;]` driving the `sqlite_lean` executable. |
| Text-free relational AST | `Silmaril.Semantics.SQLite.Relational.{Statement,Fragment}.Defs` | Typed normalized request (`Statement`, `Invocation`) consumed directly by Track D3 `CatalogExecutor` with no SQL text parsing. |

### Storage, file format, integrity, VFS, and machine layers

- **Base file & record codecs** (`Silmaril.Formats.Sqlite.{File,Varint,Record,TableLeaf,BTree,WriteProfile}`): header parsing, 1–9 byte varints, raw and decoded records, freeblock checks, packed 512-byte table leaves, and the checked two-page write profile.
- **Integrity checking** (`Silmaril.Formats.Sqlite.Integrity.*`): declarative and executable models of `PRAGMA quick_check` / `integrity_check`, covering leaf layouts, interior pages, overflow chains, page ownership, trees, foreign-key checks, and an integrated decoder/checker (`Realizes` / `decode?`).
- **Standalone storage & transaction models** (`Silmaril.Formats.Sqlite.{Wal,Attach,Commit,Locking}`): `-wal` format and recovery, `ATTACH`/`DETACH` and `aDb[]` resolution, super-journal vs per-file crash atomicity, and Unix VFS POSIX byte-range locking. **Important boundary**: these are standalone models and are not yet wired into the main-file/VFS read bridge or the Track E Pager/VFS execution paths.
- **Numbered-page tables** (`Silmaril.Formats.Sqlite.PageDatabase`): typed tables and multi-table databases over `Page.UndefArray` with read/write trace replay and framing laws.
- **Abstract VFS & machine backend** (`Silmaril.Containers.SqliteVfs`, `Silmaril.Machine.SqliteVfs`, `Silmaril.Machine.SQLite.{BTree,Pager,VFS,TrackA,TrackB}`): dependent request/reply VFS contracts, bounded read-only and read-write handlers, page acquisition/cache-hit/mutation traces, and the Track A/B read and representative-write seams.
- **Track E architecture, VM & state models** (`Silmaril.Machine.SQLite.{Architecture,Interface,VirtualMachine,Handle,Allocator,GlobalState,PublicHandle,Storage}`): checked graph of the upstream architecture diagram, bounded point-read `Interface` and `VirtualMachine` (including traced, mutable, concurrent, and isolation slices), handle/allocator resource laws, and object-graph/global-state models.
- **Native / ELF corpus verification** (`Silmaril.Elf.Corpus.Sqlite*`, `Silmaril.Compiler.C.PureSpec.Sqlite*`, `Silmaril.X86.{Concurrency.Sqlite,PureLeaf.SqliteBatchA,SqliteGetters}`, `Silmaril.Machine.{SqliteControl,SqliteMutex,SqliteRead}`): separate native-code verification slices pinned against Linux x86-64/aarch64 SQLite 3.54.1 ELF binaries (`corpus/sqlite/`).

### What is not proved

- There is **no** whole-engine equivalence proof between the Lean relational/VM models and the C SQLite 3.54.1 implementation.
- The Lemon grammar pin (`1e4e45df…`) is separate from the 3.54.1 amalgamation pin (`555e07ef…`), and the Lemon parser is not wired into `Machine.SQLite.CommandProcessor` or `Formats.Sqlite.Shell`.
- The standalone `Wal`, `Attach`, `Commit`, and `Locking` models are not consumed by the main-file `TableLeaf` / `SqliteVfs` / Track D4 readers; main-file readers assume no WAL override.
- Track D's point-read fragment and `sqlite_lean` cover narrow read/create profiles, not arbitrary SQL, joins, aggregates, general writes, query planning, or crash recovery.

## SQLELF integration opportunity

[`Silmaril.Elf.Sqlelf.Defs`](../../../Silmaril/Elf/Sqlelf/Defs.lean) ([guide](../sqlelf.md))
records the twelve tables registered by upstream SQLELF (`elf_sections`,
`elf_symbols`, `elf_instructions`, DWARF tables, etc.) over an abstract ELF
source `E`, keeping rows as duplicate-preserving lists. It already imports
`Silmaril.Semantics.SQLite.Relational.Value.Defs` and tags every column in
`SqlSchema` with a SQLite `StorageClass` and a `nullable` bit (noting that
`nullable` records whether the generator can emit SQL `NULL`, not a SQLite DDL
affinity or constraint).

Two natural, unimplemented integration paths sit on top of that shared boundary:

1. **Relational catalog projection (Track D2)**: map SQLELF's twelve row types
   into `SqlValue` cells and D2 `TableSchema` / `CheckedTable` snapshots (using
   `Silmaril.Semantics.SQLite.Relational.Catalog.Thms`) so queries over ELF
   metadata can reuse the checked snapshot and `Logic.RelationalQuery.SQLite`
   institution machinery.
2. **Virtual-table backing**: SQLELF exposes its generators through APSW
   virtual modules (with `raw_` virtual aliases when a `CacheFlag` is unset).
   Generalizing `Silmaril.Formats.Sqlite.VirtualTable` beyond its current
   `Int64`-only column carrier to `SqlValue` would allow modeling SQLELF's
   virtual-table scans and cursor lifecycle directly against the row contracts
   in `Silmaril.Elf.Sqlelf`.

Neither adapter is implemented yet; `Silmaril.Elf.Sqlelf` currently depends
only on `StorageClass` from `Semantics.SQLite.Relational.Value.Defs`.

## Active checks and test suites

| Slice | Command |
| --- | --- |
| Relational values, affinity, catalog, D3/D4 checks, query institutions | `lake build --wfail +Silmaril.Semantics.SQLite.Relational.Checks +Silmaril.Machine.SQLite.Relational.Checks +Silmaril.Logic.RelationalQuery.SQLite.Checks` |
| Track E architecture & seams | `lake build --wfail +Silmaril.Machine.SQLite.Architecture.All` and `make check-sqlite-seams` |
| File format compatibility oracle (512-byte UTF-8/UTF-16LE/UTF-16BE) | `make check CHECK_TARGETS=sqlite_file_format_compatibility` |
| Lean SQLite shell & writer profile | `make check CHECK_TARGETS="sqlite_lean sqlite_image_lean"` |
| Integrity, WAL, Attach, Commit, Locking, PageDatabase | `lake build --wfail +Silmaril.Formats.Sqlite.Integrity.Check.Thms +Silmaril.Formats.Sqlite.Integrity.Integrated.Thms +Silmaril.Formats.Sqlite.Wal.Thms +Silmaril.Formats.Sqlite.Attach.Thms +Silmaril.Formats.Sqlite.Commit.Thms +Silmaril.Formats.Sqlite.Locking.Thms +Silmaril.Formats.Sqlite.PageDatabase.Checks` |
| Lemon parser & native differential suite | `make sqlite-lemon-check` |
| Virtual tables (Lean + pinned native comparison) | `tests/formats/sqlite-virtual-table/run.sh` |
| Ordered result interchange (Arrow / Parquet / CSV / TSV) | `lake build --wfail +Silmaril.Formats.Sqlite.ResultInterop.Checks +Silmaril.Formats.Sqlite.ResultInterop.Tests` |
