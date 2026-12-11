# SQLite query-family coverage matrix

Concrete audit of which SQL statement families, expression forms, VDBE opcodes,
VFS operations, and storage paths are supported on `main` as of this writing.
Each row cites the actual source module, proof/test anchor, or names the gap.

This page does **not** declare the existing grammar "full SQLite". It records
exact supported and missing forms. For the broader layer map (values, file
format, integrity, extensions), see [the SQLite entrypoint](sqlite.md) and
[3.54.1 coverage](sqlite-coverage-3-54-1.md).

## In-progress: draft [#9640](https://github.com/hiloopai/silmaril-lean/pull/9640) (read/write/reopen session)

PR #9640 (`feat/sqlite-session-persistence`) adds a `session` subcommand to
`sqlite_lean` that accepts SQL commands on stdin, maintains `WriteProfile`
state (INSERT/UPDATE/DELETE with BEGIN/COMMIT/ROLLBACK), persists to a
standard 1024-byte SQLite image on each autocommit edit or explicit COMMIT,
and verifies file I/O round-trip on every write. **Not merged; not shipped.**
That proposal claims the same command as the [packed file session](sqlite-shell.md#packed-file-sessions).
The shipped session never selects its implicit sample or fixed SELECT parser.
The rows marked "(#9640, draft)" describe only that proposal. Its checks are native persisted-image
integrity checks (the writer output passes `sqlite3` `integrity_check`) and
per-statement differential assertions; these are distinct mechanisms.

---

## 1. SQL statement families

### 1a. Supported on main

| Statement family | Layer | Source module(s) | Anchors | Profile limits |
| --- | --- | --- | --- | --- |
| **SELECT … WHERE rowid = ?1** (point read) | Machine.SQLite (Track D) | [`Machine/SQLite/Tokenizer/Defs.lean`](../../../Silmaril/Machine/SQLite/Tokenizer/Defs.lean), [`Parser/Defs.lean`](../../../Silmaril/Machine/SQLite/Parser/Defs.lean), [`CodeGenerator/Defs.lean`](../../../Silmaril/Machine/SQLite/CodeGenerator/Defs.lean), [`CommandProcessor/Defs.lean`](../../../Silmaril/Machine/SQLite/CommandProcessor/Defs.lean) | `Parser.parse_some_iff_grammar` **P**, `Tokenizer.tokenize_print_eq` **P**, `CommandProcessor.Execute.execute_corresponds` **P/c** | Single unquoted column, single table, `rowid = ?1` predicate only. No aliases, no expressions, no joins, no subqueries, no GROUP BY/ORDER BY/LIMIT/HAVING. ASCII case-folded identifiers. |
| **SELECT … FROM sample** (fixed-table shell) | Formats.Sqlite.Shell | [`Shell/Defs.lean`](../../../Silmaril/Formats/Sqlite/Shell/Defs.lean), [`Shell/Parser/Thms.lean`](../../../Silmaril/Formats/Sqlite/Shell/Parser/Thms.lean) | `Shell.parse?` **D**, `Shell.execute` **D**, `Shell.Parser.parse_roundtrip` **P** | Fixed table `sample(id INTEGER PRIMARY KEY, amount INTEGER NOT NULL)`. Columns: `*`, `id`, `amount`, `id,amount`, `amount,id`. Optional `WHERE id = <i64>`, `ORDER BY id [ASC|DESC]`, `LIMIT n [OFFSET n]`. No general WHERE, no expressions, no joins. |
| **CREATE TABLE** (executable shell) | tools/sqlite-lean | [`SqliteCreate.lean`](../../../tools/sqlite-lean/SqliteCreate.lean), [`Shell/Defs.lean`](../../../Silmaril/Formats/Sqlite/Shell/Defs.lean) | `sqlite_lean create` **T** (3.54.1 `integrity_check` passes) | Creates the fixed `sample` table only. Not a general DDL engine. |
| **CREATE / DROP TABLE, INSERT, SELECT, UPDATE, DELETE** (in memory) | tools/sqlite-lean | [Session driver](../../../tools/sqlite-lean/SqliteCreate/Session.lean) | [Process checks](../../../tests/formats/sqlite-shell/check_memory.py) **T** | [Typed rowid tables](sqlite-shell.md#accepted-sql) in one ephemeral database. |
| **Transactions and savepoints** (in memory) | tools/sqlite-lean, Machine.SQLite.Session.Savepoint | [Session driver](../../../tools/sqlite-lean/SqliteCreate/Session.lean), [stack theorems](../../../Silmaril/Machine/SQLite/Session/Savepoint/Thms.lean) | [Oracle checks](../../../tests/formats/sqlite-shell/check_transactions.py) **T** | [BEGIN, COMMIT/END, ROLLBACK, SAVEPOINT, ROLLBACK TO, RELEASE](sqlite-shell.md#transactions-and-savepoints) cover schema and rows. No file publication or locking. |
| **Packed file sessions** | tools/sqlite-lean, Formats.Sqlite.File.LeafCatalog | [Snapshot adapter](../../../tools/sqlite-lean/SqliteCreate/Session/LeafSnapshot.lean), [file boundary](../../../tools/sqlite-lean/SqliteCreate/Session/SnapshotFile.lean) | [File checks](../../../tests/formats/sqlite-shell/check_file.py) **T** | [Typed CRUD, transactions and reopen](sqlite-shell.md#packed-file-sessions) for one exclusively owned STRICT packed 512-byte leaf catalog on Linux. |
| **Transaction syntax** (Lemon grammar) | Formats.Sqlite.Sql.Transactions.Lemon | [`Sql/Transactions/Lemon/Defs.lean`](../../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Defs.lean), [`Language/Defs.lean`](../../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Language/Defs.lean), [`Correspondence/Thms.lean`](../../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Correspondence/Thms.lean) | `Correspondence.transactionAgreement` **P** | BEGIN/COMMIT/ROLLBACK/SAVEPOINT/RELEASE syntax recognized by the upstream Lemon push parser. Grammar agreement proved. No execution semantics. |

### 1b. In-progress (draft #9640, not merged)

| Statement family | Source | Status |
| --- | --- | --- |
| INSERT INTO sample VALUES (…) | PR #9640 `WriteProfile.Checked` | Draft, per-statement differential + native `integrity_check` |
| UPDATE sample SET amount = … WHERE id = … | PR #9640 | Draft |
| DELETE FROM sample WHERE id = … | PR #9640 | Draft |
| BEGIN / COMMIT / ROLLBACK | PR #9640 session state | Draft, against the fixed `sample` table only |

### 1c. Missing (not modeled on main)

| Statement family | Notes |
| --- | --- |
| General SELECT (joins, subqueries, CTEs, UNION, INTERSECT, EXCEPT) | Shell scans and point reads address one table per statement. |
| INSERT / UPDATE / DELETE (general) | Sessions admit literal inserts and keyed edits in memory or in the packed file profile. |
| CREATE TABLE (general DDL, CHECK, DEFAULT, GENERATED, WITHOUT ROWID) | The in-memory shell admits a subset of typed rowid tables, including STRICT. |
| CREATE INDEX / DROP INDEX | No model. Index b-tree format is partially modeled in Integrity only (leaf type 10). |
| CREATE VIEW / DROP VIEW / CREATE TRIGGER / DROP TRIGGER | No model. |
| ALTER TABLE (RENAME, ADD COLUMN, DROP COLUMN) | No model. |
| ATTACH / DETACH (execution) | Standalone format model (`Formats.Sqlite.Attach`); no execution wiring. |
| VACUUM / ANALYZE / REINDEX | No model. |
| EXPLAIN / EXPLAIN QUERY PLAN | No model. |
| PRAGMA (execution beyond integrity_check modeling) | Integrity models cover `quick_check`/`integrity_check` verdicts; no PRAGMA execution. |
| Window functions, aggregate functions, GROUP BY, HAVING | No model. |
| Collation beyond BINARY (NOCASE, RTRIM, user-defined) | Names only; no semantic definitions. |
| Expression evaluation (arithmetic, CASE, CAST, LIKE, GLOB, IN, BETWEEN, COALESCE, IIF) | No expression evaluator. The `Affinity.apply` rules cover type coercion only. |
| Compound operators (UNION ALL, INTERSECT, EXCEPT) | No model. |
| VALUES clause (multi-row) | No model. |
| UPSERT (ON CONFLICT) | No model. |
| RETURNING clause | No model. |

---

## 2. Parser / grammar coverage

### 2a. Upstream Lemon grammar (full acceptance, no AST)

| Component | Source | Anchors |
| --- | --- | --- |
| Full upstream `parse.y` CFG (default + extended config) | [`Grammar/Lemon/Emitted/`](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Emitted/Defs.lean), [`Normalized/`](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Normalized/Defs.lean) | `source_accepted_iff_grammar_derivation` **P** |
| LR(0) items, FIRST sets, lookahead, action/goto tables | [`Pinned/`](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/Defs.lean), [`Actions/`](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/Actions/Thms.lean), [`Construction/`](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/Construction/Thms.lean) | `Pinned.Actions.action_deterministic` **P**, `Construction.constructed_matches_normalized` **P** |
| Logical oracle (DFA discovery from normalized grammar) | [`Normalized/Logical/`](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Normalized/Logical/Thms.lean) | `Logical.certificate_discovery` **P** (Default + Extended) |
| Push-parser runtime | [`Pinned/Input.lean`](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/Input.lean), [`Machine/SQLite/Parser/Lemon/`](../../../Silmaril/Machine/SQLite/Parser/Lemon/Defs.lean) | `Validation.parser_accepts_iff_grammar` **P** |
| Source-loop certified acceptance | [`Emitted/SourceLoop/`](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Emitted/SourceLoop/Thms.lean) | `SourceLoop.Acceptance.accepted_iff_sourced` **P** |

The Lemon grammar is pinned to SQLite commit `1e4e45df2465b56feeccc75f413be502768f95a9`
(separate from the 3.54.1 amalgamation). It accepts the full SQL surface syntax
(all CREATE/ALTER/DROP, all SELECT variants, all DML, EXPLAIN, PRAGMA, etc.) but
produces **no AST**. It is a pure acceptance oracle: "this token stream is a valid
SQLite SQL statement". The push parser is not wired into `Machine.SQLite.CommandProcessor`
or `Formats.Sqlite.Shell`.

### 2b. Point-read parser (narrow fragment, with AST)

Covers exactly: `SELECT <column> FROM <table> WHERE rowid = ?1 [;]`.
See `Machine/SQLite/Tokenizer/Defs.lean` and `Parser/Defs.lean`.

### 2c. Fixed-table shell parser (narrow fragment, with Query AST)

Covers: `SELECT (* | col [, col]) FROM sample [WHERE id = <i64>] [ORDER BY id [ASC|DESC]] [LIMIT n [OFFSET n]] [;]`.
See `Formats/Sqlite/Shell/Defs.lean`.

### 2d. Gap: general SQL AST

There is no general SQL AST type. The relational `Statement`
(`Semantics/SQLite/Relational/Statement/Defs.lean`) is a typed request with one
table reference and one column. The shell's
[`SqliteSession.Statement`](../../../tools/sqlite-lean/SqliteCreate/Session/Database.lean)
covers a small DDL and CRUD grammar without expressions. The Lemon grammar
does not produce a parse tree.

---

## 3. AST → VDBE compiler

### 3a. Supported

| Compilation path | Source | Anchors | Output |
| --- | --- | --- | --- |
| Point-read request → 6-instruction `pointProgram` | [`Machine/SQLite/CodeGenerator/Defs.lean`](../../../Silmaril/Machine/SQLite/CodeGenerator/Defs.lean), [`Bytecode/Defs.lean`](../../../Silmaril/Machine/SQLite/CodeGenerator/Bytecode/Defs.lean) | `Bytecode.compiles_to_point_program` **P** | `[OpenRead, Int64, SeekRowid, Column, ResultRow, Halt]` |
| Fixed-table scan / seek programs | [`Shell/Defs.lean`](../../../Silmaril/Formats/Sqlite/Shell/Defs.lean) | `Shell.scan`, `Shell.seek` **D** | 6–7 instruction programs (`OpenRead`, `Rewind`/`Next` or `SeekRowid`, `Column`, `ResultRow`, `Halt`) |
| Writable VM compilation (#9640 scope, draft) | [`Machine/SQLite/VirtualMachine/Writable/Compile/`](../../../Silmaril/Machine/SQLite/VirtualMachine/Writable/Compile/Defs.lean) | `Compile.compiled_program_safe` **P/c** | Fixed INSERT/UPDATE/DELETE programs for the sample table |

### 3b. Gap: general compilation

No general SQL → VDBE compiler exists. The existing compilers produce fixed
instruction sequences for predetermined statement shapes. Query planning,
optimization, index selection, join ordering, and expression compilation are
not modeled.

---

## 4. VDBE interpreter

### 4a. Supported opcodes (Formats.Sqlite.Vdbe)

The VDBE interpreter at [`Formats/Sqlite/Vdbe/Defs.lean`](../../../Silmaril/Formats/Sqlite/Vdbe/Defs.lean)
implements these typed instructions with full execution semantics:

| Opcode | Category | Proof/test anchors |
| --- | --- | --- |
| `Init` | Control flow | `InstructionStep.init` **P** |
| `Goto` | Control flow | `InstructionStep.goto` **P** |
| `Halt` | Control flow | `InstructionStep.halt` **P** |
| `Integer` | Register load (Int32) | `InstructionStep.integer` **P** |
| `Int64` | Register load (Int64 via P4 or split P1/P3) | `InstructionStep.int64` **P** |
| `String8` | Register load (UTF-8 text) | `InstructionStep.string8` **P** |
| `Null` | Register clear (range) | `InstructionStep.null` **P** |
| `Copy` | Register copy (sequential) | `InstructionStep.copy` **P** |
| `OpenRead` | Cursor open (rowid table) | `InstructionStep.openRead` **P** |
| `Rewind` | Cursor position (first) | `InstructionStep.rewind` **P** |
| `Next` | Cursor advance | `InstructionStep.next` **P** |
| `Column` | Column read | `InstructionStep.column` **P** |
| `Rowid` | Rowid read | `InstructionStep.rowid` **P** |
| `ResultRow` | Output emission | `InstructionStep.resultRow` **P** |
| `SeekRowid` | Index seek | `InstructionStep.seekRowid` **P** |

Fuel-bounded execution (`run`), small-step `Step`/`Trace` relations, and
`RunResult` (halted / exhausted / fault) are proved. Raw instruction decode
(`decode?`) lowers from named `RawInstruction` to typed `Instruction` with
P5=0 and validates operand forms.

### 4b. Machine.SQLite.VirtualMachine layers

The `Machine.SQLite.VirtualMachine` module re-exports the VDBE core and adds:

| Layer | Source | Description |
| --- | --- | --- |
| Point-query `pointProgram` | [`VirtualMachine/Defs.lean`](../../../Silmaril/Machine/SQLite/VirtualMachine/Defs.lean) | Fixed 6-instruction sequence |
| Traced VM | [`Traced/Defs.lean`](../../../Silmaril/Machine/SQLite/VirtualMachine/Traced/Defs.lean) | Execution with VFS trace collection |
| Mutable VM | [`Mutable/Defs.lean`](../../../Silmaril/Machine/SQLite/VirtualMachine/Mutable/Defs.lean) | Read-write execution model |
| Concurrent VM | [`Concurrent/Defs.lean`](../../../Silmaril/Machine/SQLite/VirtualMachine/Concurrent/Defs.lean) | Multi-connection isolation model |
| Isolation | [`Isolation/Defs.lean`](../../../Silmaril/Machine/SQLite/VirtualMachine/Isolation/Defs.lean) | Transaction isolation properties |
| Writable VM | [`Writable/Defs.lean`](../../../Silmaril/Machine/SQLite/VirtualMachine/Writable/Defs.lean) | Write operations (INSERT/UPDATE/DELETE) |
| Writable compile | [`Writable/Compile/Defs.lean`](../../../Silmaril/Machine/SQLite/VirtualMachine/Writable/Compile/Defs.lean) | Fixed write-program compilation |

### 4c. Missing opcodes (selected, not exhaustive)

The ~180 SQLite opcodes not modeled include: `Add`, `Subtract`, `Multiply`,
`Divide`, `Remainder`, `Concat`, `Function`, `AggStep`, `AggFinal`,
`OpenWrite`, `Insert`, `Delete`, `IdxInsert`, `IdxDelete`, `CreateTable`,
`CreateIndex`, `Sort`, `SorterOpen`, `SorterInsert`, `SorterSort`,
`SorterNext`, `Compare`, `Jump`, `If`, `IfNot`, `IsNull`, `NotNull`,
`Eq`, `Ne`, `Lt`, `Le`, `Gt`, `Ge`, `And`, `Or`, `Not`, `BitAnd`,
`BitOr`, `ShiftLeft`, `ShiftRight`, `Cast`, `Affinity`, `MakeRecord`,
`Count`, `Savepoint`, `Transaction`, `ReadCookie`, `SetCookie`, `OpenEphemeral`,
`OpenAutoindex`, `OpenPseudo`, `Close`, `ColumnsUsed`, `SeekGE`, `SeekGT`,
`SeekLE`, `SeekLT`, `Found`, `NotFound`, `NoConflict`, `NotExists`,
`Sequence`, `NewRowid`, `RowSetAdd`, `RowSetRead`, `RowSetTest`,
`Program`, `Param`, `FkCounter`, `FkIfZero`, `MemMax`, `IfPos`,
`IfNotZero`, `DecrJumpZero`, `IncrVacuum`, `Expire`, `TableLock`,
`VBegin`, `VCreate`, `VDestroy`, `VOpen`, `VFilter`, `VColumn`,
`VNext`, `VRename`, `VUpdate`, `Pagecount`, `MaxPgcnt`, `Trace`,
`Noop`, `Explain`, etc.

---

## 5. VFS and storage layer

### 5a. VFS operations modeled

| VFS operation | Source | Coverage |
| --- | --- | --- |
| Named file open (read-only, read-write) | [`Machine/SQLite/VFS/Defs.lean`](../../../Silmaril/Machine/SQLite/VFS/Defs.lean) | URI `file:NAME[?mode=ro|rw]` and plain name. `parseOpen` proved sound **P**. |
| Page read (xRead) | [`Machine/SqliteVfs/PageRead/`](../../../Silmaril/Machine/SqliteVfs/PageRead/Defs.lean) | Bounded read with acquire/release, cache-hit, mutation traces, write extent, reopen. Extensive proofs. |
| File view & table leaf admission | [`Machine/SqliteVfs/FileView/`](../../../Silmaril/Machine/SqliteVfs/FileView/Thms.lean) | Admission, interior child selection, owned layout, VDBE leaf. |
| Read-only VFS contract | [`Containers/SqliteVfs/`](../../../Silmaril/Containers/SqliteVfs/Defs.lean) | Dependent request/reply VFS contract with fragment-level read proofs. |
| Track A read handler | [`Machine/SQLite/TrackA/Read/`](../../../Silmaril/Machine/SQLite/TrackA/Read/Defs.lean) | Bounded read interaction with adapter and correspondence proofs. |
| Track B read handler | [`Machine/SQLite/TrackB/Read/`](../../../Silmaril/Machine/SQLite/TrackB/Read/Defs.lean) | Alternative read path with interaction proofs. |
| Track A write | [`Machine/SqliteVfs/TrackA/Write/`](../../../Silmaril/Machine/SqliteVfs/TrackA/Write/Defs.lean) | Write correspondence and backing proofs. |
| Pager | [`Machine/SQLite/Pager/`](../../../Silmaril/Machine/SQLite/Pager/Defs.lean) | Transaction-level pager model. |

### 5b. VFS carriers (current)

| Carrier | Description | Source |
| --- | --- | --- |
| `FileState` / `FileMap` (path → file) | Named-file map; `Path → Option File` | [`Machine/SQLite/VFS/Defs.lean`](../../../Silmaril/Machine/SQLite/VFS/Defs.lean) |
| `Page.UndefArray` (numbered pages) | Fixed-size page arrays for `PageDatabase` | [`Formats/Sqlite/PageDatabase/Defs.lean`](../../../Silmaril/Formats/Sqlite/PageDatabase/Defs.lean) |

### 5c. VFS gaps (explicitly deferred)

- No VFS switching, authorization callbacks, busy handlers, or concurrency
  control in the VFS layer. The abstract VFS contracts are single-connection
  read or read-write.
- No WAL-mode xRead overlay: main-file readers assume no WAL frames pending.
  The standalone `Formats.Sqlite.Wal` model is not consumed by the VFS or
  pager.
- No shared-memory (xShmMap, xShmLock) for WAL-mode concurrent readers.
- No xFileControl, xSectorSize, xDeviceCharacteristics modeling.

---

## 6. Storage and file-format layer

| Component | Source | Status |
| --- | --- | --- |
| Varint (1–9 byte, complete) | [`Formats/Sqlite/Varint/`](../../../Silmaril/Formats/Sqlite/Varint/Defs.lean) | `read?_encode` roundtrip **P** (every UInt64). Complete. |
| Record format (serial types 0–9, ≥12) | [`Formats/Sqlite/Record/`](../../../Silmaril/Formats/Sqlite/Record/Defs.lean) | `parse?_admission`, `parse?_layout` **P**. Types 10, 11 rejected (documented reserved). |
| Table leaf page (type 13, 512-byte) | [`Formats/Sqlite/TableLeaf/`](../../../Silmaril/Formats/Sqlite/TableLeaf/Defs.lean) | Packed page, zero fragments, reserved=0, UTF-8 only. |
| File header (100-byte) | [`Formats/Sqlite/File/`](../../../Silmaril/Formats/Sqlite/File/Defs.lean) | `parseHeader?_frame` **P**. |
| Write profile (two-page image) | [`Formats/Sqlite/File/WriteProfile/`](../../../Silmaril/Formats/Sqlite/File/WriteProfile/Defs.lean), [`Checked/`](../../../Silmaril/Formats/Sqlite/File/WriteProfile/Checked/Defs.lean) | `encode_parse_image` **P**, `Checked.open_iff_fits` **P**. |
| B-tree leaf write | [`Formats/Sqlite/BTree/LeafWrite/`](../../../Silmaril/Formats/Sqlite/BTree/LeafWrite/Defs.lean) | Cell roundtrip proofs **P**. |
| Freeblocks | [`Formats/Sqlite/File/Freeblocks/`](../../../Silmaril/Formats/Sqlite/File/Freeblocks/Defs.lean) | Standalone read **P**. Not consumed by page readers. |
| Integrity (leaves, interior, overflow, ownership, trees, integrated) | [`Formats/Sqlite/Integrity/`](../../../Silmaril/Formats/Sqlite/Integrity/README.md) | `checkFile_checked` **P/c**, trichotomy **P**. |
| WAL format/recovery | [`Formats/Sqlite/Wal/`](../../../Silmaril/Formats/Sqlite/Wal/Defs.lean) | Standalone. Not wired into VFS readers. |
| ATTACH/DETACH | [`Formats/Sqlite/Attach/`](../../../Silmaril/Formats/Sqlite/Attach/Defs.lean) | Standalone. Not wired into execution. |
| Crash-atomic commit | [`Formats/Sqlite/Commit/`](../../../Silmaril/Formats/Sqlite/Commit/Defs.lean) | Standalone model. |
| POSIX byte-range locking | [`Formats/Sqlite/Locking/`](../../../Silmaril/Formats/Sqlite/Locking/Defs.lean) | Standalone model. |
| Numbered-page database | [`Formats/Sqlite/PageDatabase/`](../../../Silmaril/Formats/Sqlite/PageDatabase/Defs.lean) | `replays_frame` **P**. |
| Int table | [`Formats/Sqlite/IntTable/`](../../../Silmaril/Formats/Sqlite/IntTable/Defs.lean) | Typed int-keyed table. |
| B-tree query read model | [`Formats/Sqlite/BTree/Query/ReadModel/`](../../../Silmaril/Formats/Sqlite/BTree/Query/ReadModel/Defs.lean) | Abstract ordered key-value model for VDBE cursor. |

---

## 7. Relational/semantic models

| Component | Source | Description |
| --- | --- | --- |
| `SqlValue` / `StorageClass` / `Value P` | [`Semantics/SQLite/Relational/Value/Defs.lean`](../../../Silmaril/Semantics/SQLite/Relational/Value/Defs.lean) | Non-NaN Real, encoding-tagged Text, optional subtype + pointer. |
| Affinity (write coercion) | [`Relational/Affinity/Defs.lean`](../../../Silmaril/Semantics/SQLite/Relational/Affinity/Defs.lean) | Full §3.1 precedence, STRICT types. `strict_result_accepted` **P**. |
| Schema / Catalog | [`Relational/Schema/Defs.lean`](../../../Silmaril/Semantics/SQLite/Relational/Schema/Defs.lean), [`Catalog/Defs.lean`](../../../Silmaril/Semantics/SQLite/Relational/Catalog/Defs.lean) | `TableSchema`, `CheckedTable`, `PackedDatabase`, `Snapshot`. |
| Point-read executor | [`Relational/Executor/Defs.lean`](../../../Silmaril/Semantics/SQLite/Relational/Executor/Defs.lean) | `Executor.Sound` **P/c**, `CatalogExecutor.denote` |
| Fragment with UB | [`Relational/Fragment/Defs.lean`](../../../Silmaril/Semantics/SQLite/Relational/Fragment/Defs.lean) | `HostRequest.explicit` and `catastrophic` for bindFinalized UB. |
| Isolation / Cancel | [`Semantics/SQLite/Isolation/`](../../../Silmaril/Semantics/SQLite/Isolation/Api/Defs.lean) | API safety **P**, cancel liveness and compile **P**. |
| Query institution | [`Logic/RelationalQuery/SQLite/`](../../../Silmaril/Logic/RelationalQuery/SQLite/Defs.lean) | `PointRead.sat_iff_denote` **P**. |
| Relational bridge (D4) | [`Machine/SQLite/Relational/Bridge/`](../../../Silmaril/Machine/SQLite/Relational/Bridge/Defs.lean) | `execute_corresponds` **P/c**, `execute_cold_warm` **P/c**. |
| Result interchange | [`Formats/Sqlite/ResultInterop/`](../../../Silmaril/Formats/Sqlite/ResultInterop/Defs.lean) | Arrow IPC, Parquet, CSV/TSV roundtrip with UTF-8 layer. |

---

## 8. Extensions

| Extension | Source | Coverage |
| --- | --- | --- |
| Date/time functions | [`Formats/Sqlite/DateTime/`](../../../Silmaril/Formats/Sqlite/DateTime/Defs.lean) | Pure date/time, effects, SQL binding, nominal leap, Windows DST. |
| Geopoly | [`Formats/Sqlite/Geopoly/`](../../../Silmaril/Formats/Sqlite/Geopoly/Defs.lean) | Polygon definitions and SQL interface. |
| R-Tree | [`Machine/SQLite/Spatial/RTree/`](../../../Silmaril/Machine/SQLite/Spatial/RTree/Defs.lean) | R-tree spatial index model. |
| Z-order | [`Formats/Sqlite/Zorder/`](../../../Silmaril/Formats/Sqlite/Zorder/Defs.lean) | Z-order curve interleaving. |
| Virtual tables (read-only) | [`Formats/Sqlite/VirtualTable/`](../../../Silmaril/Formats/Sqlite/VirtualTable/Defs.lean) | `xBestIndex`, cursor lifecycle, omit/ordering hints. Int64-only columns. |

---

## 9. Executable and native verification

| Executable/check | Source | Description |
| --- | --- | --- |
| `sqlite_lean` CLI (create/schema/query) | [`tools/sqlite-lean/`](../../../tools/sqlite-lean/) | Fixed-table Lean shell: create, schema dump, query over sample table. |
| `sqlite_image_lean` | [`tools/sqlite-image-lean/`](../../../tools/sqlite-image-lean/) | Image write/read checks. |
| Lemon parser differential suite | [`tools/sqlite-lemon/`](../../../tools/sqlite-lemon/) | Native differential: Lemon push-parser output vs certified tables. |
| Native ELF corpus verification | [`Silmaril/Elf/Corpus/Sqlite*`](../../../Silmaril/Elf/Corpus/) | x86-64/aarch64 SQLite 3.54.1 binaries: varint, state ops, leaves, mutex, allocator, etc. |
| C pure-spec | [`Silmaril/Compiler/C/PureSpec/Sqlite/`](../../../Silmaril/Compiler/C/PureSpec/Sqlite/) | Diagnostic predicates, timeout. |
| x86 getters | [`Silmaril/X86/SqliteGetters/`](../../../Silmaril/X86/SqliteGetters/) | Stock 3.54.1 guarded field getters. |
| x86 pure-leaf batch | [`Silmaril/X86/PureLeaf/SqliteBatchA/`](../../../Silmaril/X86/PureLeaf/SqliteBatchA/) | Pure-function leaf soundness. |
| x86 concurrency (release) | [`Silmaril/X86/Concurrency/Sqlite/`](../../../Silmaril/X86/Concurrency/Sqlite/) | Release ordering for atomic operations. |
| Container VFS fragments | [`Silmaril/Containers/SqliteVfs/`](../../../Silmaril/Containers/SqliteVfs/) | Fragment contracts, completed observation, page read, mutation trace. |

---

## 10. Module ownership and boundaries

### Regions owning SQLite modules

| Region | SQLite modules | deps used |
| --- | --- | --- |
| **Formats** | `Silmaril.Formats.Sqlite.*` (file format, varint, record, table leaf, B-tree, write profile, grammar, shell, integrity, WAL, attach, commit, locking, page database, VDBE, virtual table, result interop, geopoly, zorder, datetime, SQL transactions) | Prelude, Semantics, Numeric, Crypto, Logic |
| **Semantics** | `Silmaril.Semantics.SQLite.*` (relational values/affinity/catalog/schema/executor/statement/fragment, isolation/cancel) | Prelude |
| **Machine** | `Silmaril.Machine.SQLite.*` (architecture, interface, VM, handle, allocator, global state, public handle, storage, tokenizer, parser, code generator, command processor, BTree, pager, VFS, tracks A/B, relational bridge, control, mutex, read, spatial), `Silmaril.Machine.SqliteVfs.*`, `Silmaril.Machine.SqliteControl`, `Silmaril.Machine.SqliteMutex`, `Silmaril.Machine.SqliteRead` | Prelude, Semantics, Logic, Numeric, Crypto, Formats, SSA |
| **Logic** | `Silmaril.Logic.RelationalQuery.SQLite` | Prelude, Semantics |
| **Containers** | `Silmaril.Containers.SqliteVfs.*` | Prelude, Semantics, Logic, Crypto, Formats, Machine, Process, Elf, Servers, Cli, Games, Wasm |
| **Elf** | `Silmaril.Elf.Corpus.Sqlite*`, `Silmaril.Elf.Staged.Corpus.Sqlite*` | Prelude, Semantics, Formats, Machine, Process, Project, Cli, Cerberus |
| **Compiler** | `Silmaril.Compiler.C.PureSpec.Sqlite` | Prelude, Semantics, Logic, Cerberus, Machine |
| **Project** | `Silmaril.Project.Formats.SqliteDateTime` | Numeric, Formats, Logic, Process, Wasm, Machine, Cli, Cerberus, Compiler |
| **Cli** | `Silmaril.Cli.Spec.{SqliteShell,LeanSqliteShell}` | Logic |

### Key import boundaries

- The Lemon grammar (`Formats.Sqlite.Grammar.Lemon`) is **not** imported by
  `Machine.SQLite.CommandProcessor` or `Formats.Sqlite.Shell`. Each has its
  own narrow parser.
- The standalone models (`Wal`, `Attach`, `Commit`, `Locking`) are **not**
  imported by the VFS readers, the Track D bridge, or the shell.
- The relational `SqlValue` and format-level `Formats.Sqlite.Value` are
  **separate** types bridged only via `Bridge.transferCell`.
- The integrity slice uses an injected `Interpretation` and is not wired into
  the executable shell or the relational executor.

---

## 11. Test suites (concrete anchors)

| Test suite | Location | SQL operations exercised |
| --- | --- | --- |
| File-format compatibility | [`tests/formats/sqlite-tranche/`](../../../tests/formats/sqlite-tranche/) | CREATE TABLE, INSERT, SELECT, PRAGMA page_size/encoding/integrity_check |
| Shell & write profile | [`tests/formats/sqlite-shell/`](../../../tests/formats/sqlite-shell/) | SELECT, INSERT, UPDATE, BEGIN, COMMIT, ROLLBACK, VACUUM, PRAGMA; varint, cell roundtrip, page fields |
| Split leaf | [`tests/formats/sqlite-split-leaf/`](../../../tests/formats/sqlite-split-leaf/) | CREATE TABLE, INSERT, SELECT (point queries, ordered scan on 512-byte leaf) |
| Virtual table | [`tests/formats/sqlite-virtual-table/`](../../../tests/formats/sqlite-virtual-table/) | xBestIndex/xFilter contract, cursor traces, SELECT against virtual table |
| Lemon automaton | [`tests/formats/sqlite-lemon/`](../../../tests/formats/sqlite-lemon/) | Transaction statement parsing (BEGIN, COMMIT, ROLLBACK, SAVEPOINT); automaton validation |
| DateTime native | [`tests/formats/sqlite-datetime/`](../../../tests/formats/sqlite-datetime/) | julianday, strftime, datetime, unixepoch, date, time, timediff |
| Geopoly | [`tests/formats/sqlite-geopoly/`](../../../tests/formats/sqlite-geopoly/) | geopoly_contains_point, geopoly_overlap, geopoly_within, CREATE VIRTUAL TABLE |
| Result CSV/Parquet/text | [`tests/formats/sqlite-result-csv/`](../../../tests/formats/sqlite-result-csv/), [`-parquet/`](../../../tests/formats/sqlite-result-parquet/), [`-text/`](../../../tests/formats/sqlite-result-text/) | Result-set encoding/decoding roundtrips |
| TLA+/Quint file commit | [`tests/semantics/tla-quint/check-sqlite.cjs`](../../../tests/semantics/tla-quint/check-sqlite.cjs) | File-commit state machine (FileStep relation) |
| Lemon differential | [`tools/sqlite-lemon/check.sh`](../../../tools/sqlite-lemon/check.sh) | Push-parser output vs certified tables |
| Spatial native | [`tools/sqlite-spatial-native/`](../../../tools/sqlite-spatial-native/) | CREATE VIRTUAL TABLE, INSERT, SELECT with R-Tree/Geopoly SQL |
| Wasm varint | [`tools/sqlite-wasm/`](../../../tools/sqlite-wasm/), [`tools/sqlite-wasm-varint/`](../../../tools/sqlite-wasm-varint/) | sqlite3GetVarint/PutVarint at every byte width (1–9), Wasm function-body verification |
| Pure-leaf x86 | [`tools/sqlite-leaf-check/`](../../../tools/sqlite-leaf-check/), [`tools/sqlite-pure-leaf/`](../../../tools/sqlite-pure-leaf/) | Exact final-state proofs for sqlite3_libversion_number, sqlite3_threadsafe, sqlite3MemRoundup, etc. |
| Getter batches | [`tools/sqlite-getters-batch-c/`](../../../tools/sqlite-getters-batch-c/), [`-d/`](../../../tools/sqlite-getters-batch-d/), [`-e/`](../../../tools/sqlite-getters-batch-e/) | 20+ struct field accessor and guarded getter proofs |
| Diagnostic predicates | [`tools/sqlite-diagnostic-predicates/`](../../../tools/sqlite-diagnostic-predicates/) | isFatalError, allowedOp, operatorMask, countLeadingZeros (all 32-bit inputs) |
| Initialized image | [`tools/sqlite-initialized-image/`](../../../tools/sqlite-initialized-image/) | ELF jump-slot linking to retained SQLite DSO |
| Replay ledger | [`tools/sqlite-replay-ledger/`](../../../tools/sqlite-replay-ledger/) | 330-entry audit inventory (40 linked ELF names, 323 entries) |

---

## 12. Skeleton for planned components

The target architecture is a single-threaded fixed type-parametric VFS with
independently pluggable: SQL parser, fallible AST→VDBE compiler, VDBE
interpreter (optional independent state/effects). A composed SQL interpreter
sits above them; the VDBE interpreter uses typed abstract SQLite ops
implemented separately via named VFS ops. Free and Path→File VFS carriers
(later name permutations/injections); no VFS switching/auth/busy/concurrency
now. A separate abstract UB effect interprets omitted input cases as
unspecified; ordinary concrete errors stay errors. The aim is monotonic
components under behavior inclusion and monotone bind, with eventual reuse
under a concurrency-aware handler.

### 12a. Current state against that skeleton

| Skeleton component | Exists on main? | Main-branch anchor | Gap |
| --- | --- | --- | --- |
| **SQL parser (pluggable)** | Partial: Lemon grammar (acceptance, no AST), point-read parser (AST), shell parser (AST) | `Grammar.Lemon.Pinned`, `Machine.SQLite.Parser`, `Formats.Sqlite.Shell` | No general AST-producing parser; Lemon not wired to compilation. |
| **Fallible AST→VDBE compiler** | Partial: `CodeGenerator` (point-read), `Shell.scan`/`seek` (fixed programs) | `Machine.SQLite.CodeGenerator`, `Shell.Defs` | Fixed shapes only; no general compilation. |
| **VDBE interpreter** | Yes: `Formats.Sqlite.Vdbe` (15 opcodes, fuel-bounded, small-step + trace) | `Formats.Sqlite.Vdbe.Defs`, `Machine.SQLite.VirtualMachine.*` | ~180 opcodes missing. No write opcodes on main. |
| **Typed abstract SQLite ops via named VFS ops** | Partial: `Machine.SQLite.VFS` (named open), `Machine.SqliteVfs.PageRead` (page read) | `Machine.SQLite.VFS`, `Machine.SqliteVfs.*` | Write ops partially in `TrackA.Write`. No general op abstraction. |
| **Free VFS carrier** | Not explicitly named; `Containers.SqliteVfs` has dependent contracts | `Containers.SqliteVfs` | Could be presented as a free-monad carrier. |
| **Path→File VFS carrier** | Yes: `Machine.SQLite.VFS.FileMap` (String → Option FileState) | `Machine.SQLite.VFS.Defs` | Exists. |
| **Composed SQL interpreter** | No | — | The shell and command processor are closed; no general composition. |
| **Abstract UB effect** | Partial: `Relational.Fragment` has `UBReason.bindFinalized` | `Semantics.SQLite.Relational.Fragment.Defs` | One case only. No general abstract UB effect for omitted inputs. |
| **Monotone components under behavior inclusion** | Architecture: monotone bind and isolation exist | `Machine.SQLite.VirtualMachine.Isolation`, `Semantics.SQLite.Isolation` | Not yet organized as a reusable framework. |

### 12b. Priorities

1. **Parser**: either wire Lemon to produce an AST, or define an independent
   typed SQL AST with a pluggable parser interface.
2. **AST→VDBE compiler**: generalize beyond the fixed shapes.
3. **VDBE opcode coverage**: arithmetic, comparison, write, index, and
   aggregate ops are prerequisites for general queries.
4. **Abstract UB effect**: extend the single `bindFinalized` case to a
   general effect for omitted/unspecified input forms.
5. **Composed interpreter**: compose parser → compiler → VDBE → VFS into a
   single entry point with explicit effect boundaries.

Other live tasks (effect system, compiler framework, high-level session) are
implementing these; this document records the starting state.

---

## Related documentation

This page complements but does not replace:

- [sqlite.md](sqlite.md) — entrypoint and layer map (quick-start imports, value
  carriers, candid "what is not proved")
- [sqlite-coverage-3-54-1.md](sqlite-coverage-3-54-1.md) — per-feature 3.54.1
  coverage matrix (file format, records, catalog, WAL, extensions)
- [sqlite-track-e/coverage-v1.md](sqlite-track-e/coverage-v1.md) — Track E
  behavioral coverage inventory (API, VM, architecture)
- [sqlite-lemon.md](sqlite-lemon.md) — Lemon parser overview
- [sqlite-point-select.md](sqlite-point-select.md) — point-read compiler
- [sqlite-shell.md](sqlite-shell.md) — Lean executable shell
- [sqlite-vfs.md](sqlite-vfs.md) — abstract VFS contracts
- [sqlite-file-format.md](sqlite-file-format.md) — file and record readers
- [sqlite-virtual-tables.md](sqlite-virtual-tables.md) — virtual tables
- [sqlite-ordered-result-interop.md](sqlite-ordered-result-interop.md) — result
  interchange (Arrow, Parquet, CSV)
- [sqlite-relational-d1.md](sqlite-relational-d1.md),
  [sqlite-relational-d2.md](sqlite-relational-d2.md) — relational value and
  catalog models

In-tree READMEs:
[Integrity](../../../Silmaril/Formats/Sqlite/Integrity/README.md),
[WAL](../../../Silmaril/Formats/Sqlite/Wal/README.md),
[Attach](../../../Silmaril/Formats/Sqlite/Attach/README.md),
[Commit](../../../Silmaril/Formats/Sqlite/Commit/README.md),
[Locking](../../../Silmaril/Formats/Sqlite/Locking/README.md).
