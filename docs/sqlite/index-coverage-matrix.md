# SQLite Index Coverage Matrix

Authoritative inventory of SQLite index types, options, and access paths for
the silmaril-lean formalization. Each row documents one storage or access
category, its metadata source, what the library models today, and what remains
as a follow-up.

**Reference version:** SQLite 3.46.1 (corpus default build). The file format
is stable across releases; the only relevant 3.51.0 addition is `SQLITE_INDEX_SCAN`
in `sqlite3_index_info`, which affects the virtual-table planner interface only.
Storage layout and PRAGMA metadata are validated against the 3.46.1 corpus
build only. Claims about other versions require separate validation.
Deviations are noted where they occur.

**Official sources:**
- [File format](https://www.sqlite.org/fileformat2.html) (btree page layout,
  cell format, record format)
- [CREATE INDEX](https://www.sqlite.org/lang_createindex.html)
- [Partial indexes](https://www.sqlite.org/partialindex.html)
- [Expression indexes](https://www.sqlite.org/expridx.html)
- [WITHOUT ROWID](https://www.sqlite.org/withoutrowid.html)
- [Query planner](https://www.sqlite.org/optoverview.html) and
  [next-gen planner](https://www.sqlite.org/queryplanner-ng.html)
- [Virtual table](https://www.sqlite.org/vtab.html) mechanism
- [FTS5](https://www.sqlite.org/fts5.html),
  [FTS3/4](https://www.sqlite.org/fts3.html),
  [R*Tree](https://www.sqlite.org/rtree.html),
  [Geopoly](https://www.sqlite.org/geopoly.html)

---

## 1. Index Types (storage categories)

### 1a. Explicit B-tree indexes (`CREATE INDEX`)

| Property | Value |
|---|---|
| **Storage** | Separate B-tree (index leaf/interior pages). Key = indexed columns; payload = rowid (rowid tables) or PK columns (WITHOUT ROWID). |
| **Metadata** | `sqlite_master` row with `type='index'`, non-NULL `sql`. `PRAGMA index_list` shows `origin='c'`. |
| **Uniqueness** | Optional (`CREATE UNIQUE INDEX`). `PRAGMA index_list` column `unique=1`. |
| **Collation** | Per-column, default `BINARY`. Visible in `PRAGMA index_xinfo` column `coll`. |
| **Sort order** | Per-column `ASC` (default) or `DESC`. `PRAGMA index_xinfo` column `desc`. |
| **Partial** | Optional `WHERE` clause. `PRAGMA index_list` column `partial=1`. Predicate stored in `sql` column of `sqlite_master`; not in any PRAGMA. |
| **Expression** | Indexed expressions have `cid=-2` and empty `name` in `PRAGMA index_xinfo`. The expression text is only in `sqlite_master.sql`. |
| **Tail columns** | `index_xinfo` appends a row with `key=0` for the row locator (rowid or PK columns for WITHOUT ROWID). |
| **Current model** | `Integrity.Index.Defs`: restricted to integer/NULL `Scalar` keys, ascending, `BINARY` collation, no partial predicate, no expressions. `Integrity.Catalog.Defs.IndexDef`: `{name, table, columns: List Nat, unique: Bool}`. |
| **Follow-up** | Expression columns (`cid=-2`), `DESC`, non-BINARY collation, partial predicates, text/real/blob key domains. |

### 1b. Autoindexes from PRIMARY KEY constraints

| Property | Value |
|---|---|
| **When created** | `PRIMARY KEY` on a non-INTEGER column, or composite `PRIMARY KEY`, on a rowid table. The PK constraint generates an internal unique index. |
| **Storage** | Separate B-tree, same layout as explicit indexes. |
| **Metadata** | `sqlite_master` row with `type='index'`, **NULL** `sql`. Name pattern `sqlite_autoindex_<table>_<N>`. `PRAGMA index_list` shows `origin='pk'`, `unique=1`. |
| **Exceptions** | `INTEGER PRIMARY KEY` is a rowid alias: **no autoindex** is created. The rowid *is* the primary key. `PRAGMA index_list` returns no `origin='pk'` entry. |
| **Current model** | Not modeled. The catalog `IndexDef` has no `origin` field; the fixtures (`valid.db`) use only rowid-alias PKs. |
| **Follow-up** | Add `origin` to catalog IndexDef; fixture with non-integer PK autoindex. |

### 1c. Autoindexes from UNIQUE constraints

| Property | Value |
|---|---|
| **When created** | Column-level or table-level `UNIQUE` constraint (not `CREATE UNIQUE INDEX`). |
| **Storage** | Separate B-tree, same as explicit indexes. |
| **Metadata** | `sqlite_master` row with `type='index'`, **NULL** `sql`. Name pattern `sqlite_autoindex_<table>_<N>`. `PRAGMA index_list` shows `origin='u'`, `unique=1`. |
| **Current model** | Not modeled explicitly. Existing `UniqueHolds` checks uniqueness as a property of explicit-index entries. |
| **Follow-up** | Distinguish `origin='u'` from `origin='c'` in catalog. |

### 1d. WITHOUT ROWID table-key B-tree

| Property | Value |
|---|---|
| **Storage** | The table's own B-tree stores rows sorted by PK. This is the clustered index. File format: index leaf pages (not table leaf pages). |
| **Metadata** | `PRAGMA index_list` shows an autoindex entry with `origin='pk'`, `unique=1`. `PRAGMA table_xinfo` shows PK columns with `notnull=1` (implicit NOT NULL). `sqlite_master` table `sql` ends with `WITHOUT ROWID`. |
| **Page type** | Index B-tree pages (type 10/2), not table B-tree pages (type 13/5). The table root *is* an index-format B-tree. |
| **Secondary indexes** | Tail columns are PK columns (not rowid). `index_xinfo` shows PK columns with `key=0`. |
| **Current model** | Not modeled. `TableDef` has no `withoutRowid` field. `LeafKind` distinguishes `.table` and `.index` but does not model that a WITHOUT ROWID table's leaf is an index leaf. |
| **Follow-up** | Add `withoutRowid: Bool` to `TableDef`; model PK-as-clustered-index; validate that secondary index tails reference PK columns. |

### 1e. Rowid (implicit, not an index)

| Property | Value |
|---|---|
| **Storage** | The rowid is not a separate B-tree. It is the key of every table B-tree page (type 13/5). |
| **Metadata** | Not in `PRAGMA index_list`. Visible as `rowid`, `_rowid_`, or `oid` in queries. If `INTEGER PRIMARY KEY` is declared, that column is a rowid alias. |
| **AUTOINCREMENT** | `INTEGER PRIMARY KEY AUTOINCREMENT` stores max-used-rowid in `sqlite_sequence`. Same B-tree; no extra index. |
| **Current model** | `TableDef.rowidAlias: Option Nat` models the alias position. `Cell.rowid: Option Int64` holds the extracted rowid. |
| **Follow-up** | Model AUTOINCREMENT constraint; validate `sqlite_sequence` entry. |

---

## 2. Index Options (orthogonal to type)

These are combinable properties of explicit indexes (1a). Autoindexes (1b, 1c)
and WITHOUT ROWID table-keys (1d) always use `ASC BINARY`, no expressions, no
partial predicate.

| Option | Metadata signal | Combinable with | Current model | Follow-up |
|---|---|---|---|---|
| **UNIQUE** | `index_list.unique=1` | All options | `IndexDef.unique: Bool` | Done for explicit; add for auto |
| **DESC** | `index_xinfo.desc=1` | Per-column; with UNIQUE, partial, expression | Not modeled | Add `desc: Bool` per column |
| **Collation** | `index_xinfo.coll` (e.g. `NOCASE`, `RTRIM`, `BINARY`) | Per-column; with all options | Not modeled (assumed BINARY) | Add `collation: String` per column |
| **Partial** | `index_list.partial=1`; predicate in `sqlite_master.sql` only | With UNIQUE, expression, collation, DESC | Not modeled | Add `partial: Bool` + optional predicate SQL |
| **Expression** | `index_xinfo.cid=-2`, empty `name` | With partial, UNIQUE, collation, DESC | Not modeled | Add expression-column variant |

### NULL semantics under UNIQUE

SQLite treats NULLs as distinct for UNIQUE checking: multiple rows with NULL
in a UNIQUE column are allowed. This applies to both single-column and
composite UNIQUE indexes.

- Single NULL: `INSERT (NULL), (NULL)` both succeed under `UNIQUE(a)`.
- Composite partial NULL: `INSERT (1,NULL), (1,NULL)` both succeed under
  `UNIQUE(a,b)` because the tuple contains a NULL.

**Current model:** `UniqueHolds` in `Integrity.Index.Defs` filters out keys
containing `⊥` (NULL) before checking distinctness. This correctly implements
the SQL standard NULL-distinct semantics.

**Fixture:** `t_null_unique` and `t_null_composite` in `index-taxonomy.db`
demonstrate this.

---

## 3. Access Paths (planner, not storage)

These are not stored structures. They are transient behaviors of the query
planner and VDBE.

| Access path | Description | Storage | Current model | Follow-up |
|---|---|---|---|---|
| **Covering index** | Query reads only columns present in the index (key + tail). Planner avoids table lookup. | No extra storage; it is a property of an existing index plus a query. `EXPLAIN QUERY PLAN` shows `USING COVERING INDEX`. | Not modeled (access-path level) | Optional: model as a plan annotation, not a storage type. |
| **Automatic index** | Planner builds a transient index for a subquery or join when no suitable index exists. | Temporary B-tree in temp storage; discarded after the statement. `EXPLAIN QUERY PLAN` shows `AUTOMATIC COVERING INDEX`. | Not modeled | Out of scope for file-format; planner internals. |
| **Temp sort B-tree** | `ORDER BY` or `GROUP BY` that cannot use an existing index. | Temporary B-tree in temp storage. `EXPLAIN QUERY PLAN` shows `USE TEMP B-TREE FOR ORDER BY`. | Not modeled | Out of scope for file-format. |
| **Ephemeral table** | Used for `IN (subquery)`, materialized CTEs, compound `SELECT`. | Temporary B-tree; not persisted. | Not modeled | Out of scope for file-format. |
| **Multi-index OR** | `WHERE a=1 OR b=2` uses separate index scans merged. | No extra storage. | Not modeled | Planner-level; follow-up for query semantics. |

---

## 4. Virtual-Table Module-Specific Indexes

Virtual tables use the `xBestIndex`/`xFilter` protocol. The module decides
internally how to index data. These are **not** B-tree indexes.

### 4a. FTS5

| Property | Value |
|---|---|
| **Module** | `fts5` |
| **Internal storage** | Shadow tables: `<name>_data` (segments), `<name>_idx` (segment index, WITHOUT ROWID), `<name>_content` (original text), `<name>_docsize`, `<name>_config` (WITHOUT ROWID). |
| **Index type** | Inverted index stored as segments in `_data` blob. Not a B-tree index in the file-format sense. |
| **Metadata** | `sqlite_master` has `type='table'` with `CREATE VIRTUAL TABLE ... USING fts5(...)`. Shadow tables are visible. The autoindexes on shadow tables (e.g. `sqlite_autoindex_<name>_config_1`) are internal bookkeeping. |
| **xBestIndex** | Returns `idxNum` encoding match type; uses `MATCH` operator. |
| **Current model** | Not modeled in Silmaril. Shadow-table catalog entries exist as ordinary tables/indexes. |
| **Follow-up** | Inventory FTS5 shadow-table schema; model MATCH semantics. |

### 4b. FTS3/FTS4

| Property | Value |
|---|---|
| **Module** | `fts3` / `fts4` |
| **Internal storage** | Shadow tables: `<name>_content`, `<name>_segments`, `<name>_segdir` (with composite PK autoindex), plus `<name>_stat` and `<name>_docsize` (FTS4 only). |
| **Index type** | Inverted index in segment format. |
| **Current model** | Not modeled. |
| **Follow-up** | Lower priority than FTS5. Inventory shadow schema. |

### 4c. R*Tree

| Property | Value |
|---|---|
| **Module** | `rtree` |
| **Internal storage** | Shadow tables: `<name>_node` (R-tree nodes as blobs), `<name>_parent`, `<name>_rowid`. All use `INTEGER PRIMARY KEY`. |
| **Index type** | R-tree stored as packed binary nodes in `_node.data`. Not a B-tree index. |
| **Current model** | `Machine.SQLite.Spatial.RTree.Defs`: box geometry, queries, store with `Encloses` invariant. Int32 profile. |
| **Follow-up** | Model shadow-table schema; connect query model to xBestIndex planner. |

### 4d. Geopoly

| Property | Value |
|---|---|
| **Module** | `geopoly` (extension of R*Tree) |
| **Internal storage** | Same shadow tables as R*Tree plus `_shape` for polygon storage. |
| **Current model** | `Formats.Sqlite.Geopoly.Defs`: polygon model with SQL generation. |
| **Follow-up** | Minor; polygon model exists. Connect to R*Tree shadow tables. |

### 4e. Other virtual-table modules (extension boundary)

| Module | Compile flag | In corpus build | Sensible boundary |
|---|---|---|---|
| `dbstat` | `ENABLE_DBSTAT_VTAB` | Yes | Read-only introspection; no custom index. Inventory only. |
| `dbpage` | `ENABLE_DBPAGE_VTAB` | Yes | Read/write page access; no custom index. Inventory only. |
| `generate_series` | Built-in (3.44+) | Yes | Table-valued function; trivial xBestIndex. Inventory only. |
| `json_each` / `json_tree` | `ENABLE_JSON1` or built-in | Yes | Table-valued functions. Inventory only. |
| `pragma_*` | Built-in | Yes | PRAGMA wrappers. No custom index. |
| `csv` | Loadable extension | No | Not in default build. Outside scope. |
| `zipfile` | Loadable extension | No | Not in default build. Outside scope. |
| `fts3tokenize` | With FTS3 | Yes | Tokenizer introspection. Inventory only. |
| `stmt` | `ENABLE_STMTVTAB` | Yes | Prepared statement introspection. Inventory only. |

**Extension boundary:** The formalization models `fts5`, `rtree`, and `geopoly`
as first-class virtual-table families with shadow-table schemas. All other
modules are inventoried but not modeled: they either have no meaningful custom
indexing (dbstat, dbpage, pragma wrappers) or are loadable extensions outside
the default build.

---

## 5. Cross-Reference: PRAGMA Metadata Signals

| Signal | index_list | index_xinfo | sqlite_master | Meaning |
|---|---|---|---|---|
| `origin='c'` | Yes | — | `sql` non-NULL | Explicit `CREATE INDEX` |
| `origin='pk'` | Yes | — | `sql` NULL | Autoindex from PRIMARY KEY |
| `origin='u'` | Yes | — | `sql` NULL | Autoindex from UNIQUE constraint |
| `unique=1` | Yes | — | — | UNIQUE index |
| `partial=1` | Yes | — | Predicate in `sql` | Partial index |
| `cid=-2` | — | Yes | Expression in `sql` | Expression column |
| `cid=-1` | — | Yes | — | Rowid tail column |
| `desc=1` | — | Yes | — | Descending sort order |
| `coll` | — | Yes | — | Collation name |
| `key=0` | — | Yes | — | Tail (non-key) column |

---

## 6. What Is Modeled vs. Follow-Up Summary

### Currently modeled
- Explicit indexes with integer/NULL keys, ASC, BINARY collation, no partial, no expression
- UNIQUE constraint checking with NULL-distinct semantics
- Index ordering and correspondence (multiset equality with table)
- Catalog schema interpretation (name, table, columns, unique)
- Virtual-table module interface (xBestIndex/xFilter protocol)
- R*Tree geometry and query model
- Geopoly polygon model

### Modeled in this PR (inventory, not proofs)
- Complete taxonomy of index types with metadata signals
- Autoindex (PK and UNIQUE) as distinct `Origin` variants
- WITHOUT ROWID table-key B-tree as a storage type
- Expression and partial index as options on `IndexColumn`
- DESC and collation as column-level properties
- Virtual-table family registry with shadow-table schemas
- Covering index as an access-path annotation
- Reference fixtures exercising all variants

### Follow-up (requires cross-track coordination)

**Physical track** (PageOps #9730):
- WITHOUT ROWID page-type validation: table-key B-tree uses index-format
  pages (type 10/2); `StorageKind.clusteredTableKey` is the inventory type.
- Page-level roundtrip for secondary indexes on WITHOUT ROWID tables
  (tail columns are PK, not rowid).

**Typed KV track** (BTreeStore #9706, SparseMap #9699):
- Typed key/value semantics for index B-tree entries, mapping
  `Descriptor.keyColumns` and `Descriptor.tailColumns` to the BTreeStore
  key/value types.
- Proof obligations for autoindex correspondence (key structure matches
  the constraint that created the autoindex).

**Relational track** (Catalog, scoped AST d3260f81, symbol/access a31e7283):
- Extend the operational `Integrity.Catalog.IndexDef` with `origin`,
  `isPartial`, expression columns, DESC, collation — the `Descriptor` here
  is read-only inventory, not the proof carrier.
- Expression index key computation (requires scoped AST).
- Partial-index predicate evaluation (requires SQL expression evaluator).
- Planner access paths (covering, automatic, temp sort) — query semantics.

**Shared / minor:**
- FTS5 shadow-table integrity checking.
- AUTOINCREMENT `sqlite_sequence` validation.

**Remaining virtual-table families explicitly not modeled:**
`dbstat`, `dbpage`, `generate_series`, `json_each`/`json_tree`, `pragma_*`,
`fts3tokenize`, `stmt` — inventoried above (§4e) but outside the
formalization boundary (trivial xBestIndex or loadable extensions).
