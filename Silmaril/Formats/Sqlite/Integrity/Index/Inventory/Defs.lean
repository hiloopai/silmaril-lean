module
public import Silmaril.Formats.Sqlite.Integrity.Model.Defs

/-! # Index-type inventory

A read-only taxonomy of every SQLite index storage category, option and
access path. These types classify; they do not compute index contents or
state proof obligations. The existing restricted `IndexDef` in
`Integrity.Model.Defs` remains the carrier for decidable integrity checks
in the current scope.

**Reference:** SQLite 3.46.1 file format and PRAGMA metadata. See
`docs/sqlite/index-coverage-matrix.md` for the full matrix, official
source pointers and what each category models versus follow-up.

**Fixture:** `Integrity/Index/Fixtures/data/index-taxonomy.db` exercises
every variant below. Its generation script and PRAGMA reference are in
the adjacent `README.md`. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Index

/-! ## Origin: how the index was created -/

/-- The `origin` column of `PRAGMA index_list`. -/
inductive Origin where
  /-- Explicit `CREATE INDEX` statement. `origin = 'c'` in PRAGMA. -/
  | explicit
  /-- Autoindex from a `PRIMARY KEY` constraint (non-INTEGER PK on a rowid
      table, or any PK on a WITHOUT ROWID table). `origin = 'pk'`. -/
  | primaryKey
  /-- Autoindex from a `UNIQUE` column or table constraint.
      `origin = 'u'`. -/
  | uniqueConstraint
  deriving DecidableEq, Repr

/-- The name pattern for autoindexes: `sqlite_autoindex_<table>_<N>`. -/
def Origin.isAutoName (name : String) : Bool :=
  name.startsWith "sqlite_autoindex_"

/-! ## Collation -/

/-- SQLite built-in collation sequences. The file format and PRAGMA store
    the collation name as a string; we enumerate the standard ones. -/
inductive Collation where
  | binary
  | nocase
  | rtrim
  /-- A collation name not in the built-in set (user-defined via
      `sqlite3_create_collation`). -/
  | custom (name : String)
  deriving DecidableEq, Repr

/-- Parse a PRAGMA `index_xinfo.coll` value. -/
def Collation.ofName : String → Collation
  | "BINARY" => .binary
  | "NOCASE" => .nocase
  | "RTRIM"  => .rtrim
  | name     => .custom name

/-! ## Index column: a single key or tail position in `index_xinfo` -/

/-- What `index_xinfo.cid` means for a key column. -/
inductive ColumnRef where
  /-- A direct column reference. `cid ≥ 0`. -/
  | column (index : Nat)
  /-- An expression column. `cid = -2`, name is empty; the expression text
      is only in `sqlite_master.sql`. -/
  | expression
  deriving DecidableEq, Repr

/-- A single entry in `PRAGMA index_xinfo`, either a key column or a
    tail column (the row locator appended after the last key). -/
structure IndexXInfoEntry where
  /-- Sequence number in the index. -/
  seqno     : Nat
  /-- Column reference or expression. -/
  ref       : ColumnRef
  /-- Column name, or empty for expression and rowid-tail columns. -/
  name      : String
  /-- `true` for `DESC` sort order. -/
  desc      : Bool
  /-- Collation sequence. -/
  collation : Collation
  /-- `true` for key columns, `false` for tail columns. -/
  isKey     : Bool
  deriving DecidableEq, Repr

/-! ## Tail column classification -/

/-- The row-locator column(s) appended after the last key column. -/
inductive TailKind where
  /-- Rowid table: a single unnamed column with `cid = -1`. -/
  | rowid
  /-- WITHOUT ROWID table: the PK columns, each with `cid ≥ 0` and
      `key = 0`. -/
  | primaryKeyColumns (columns : List Nat)
  deriving DecidableEq, Repr

/-! ## Storage category -/

/-- The physical storage layout of this index's B-tree. -/
inductive StorageKind where
  /-- A separate index B-tree (pages type 10 leaf / 2 interior) on a rowid
      table. The row locator is the rowid. -/
  | secondaryRowid
  /-- A separate index B-tree on a WITHOUT ROWID table. The row locator
      consists of the parent table's PK columns. -/
  | secondaryWithoutRowid
  /-- The table-key B-tree of a WITHOUT ROWID table itself. This is the
      clustered index; its page types are index-format (10/2), not
      table-format (13/5). Visible in `PRAGMA index_list` as the
      autoindex with `origin = 'pk'`. -/
  | clusteredTableKey
  deriving DecidableEq, Repr

/-! ## Full index descriptor -/

/-- An index entry in the inventory, encompassing every metadata field that
    `PRAGMA index_list` and `PRAGMA index_xinfo` report. This is the
    wide type that the coverage matrix classifies; the restricted
    `Integrity.IndexDef` remains the operational carrier for the current
    proof scope.

    The descriptor does not include the partial-index predicate expression
    or expression-column formulas: those are stored only in
    `sqlite_master.sql` as text and require the SQL parser (scoped AST
    track, branch d3260f81). -/
structure Descriptor where
  /-- Index name. For autoindexes: `sqlite_autoindex_<table>_<N>`. -/
  name       : String
  /-- Parent table name (the `ON <table>` target). -/
  table      : String
  /-- How the index was created. -/
  origin     : Origin
  /-- Whether the index enforces a UNIQUE constraint. -/
  unique     : Bool
  /-- Whether the index has a `WHERE` clause (partial index). -/
  isPartial  : Bool
  /-- Physical storage classification. -/
  storage    : StorageKind
  /-- Key and tail columns, in `index_xinfo` order. -/
  columns    : List IndexXInfoEntry
  deriving DecidableEq, Repr

namespace Descriptor

/-- Key columns only (entries with `isKey = true`). -/
def keyColumns (d : Descriptor) : List IndexXInfoEntry :=
  d.columns.filter (·.isKey)

/-- Tail columns only (entries with `isKey = false`). -/
def tailColumns (d : Descriptor) : List IndexXInfoEntry :=
  d.columns.filter (!·.isKey)

/-- Whether any key column uses a non-default collation. -/
def hasNonBinaryCollation (d : Descriptor) : Bool :=
  d.keyColumns.any fun c => c.collation != .binary

/-- Whether any key column is descending. -/
def hasDescending (d : Descriptor) : Bool :=
  d.keyColumns.any (·.desc)

/-- Whether any key column is an expression. -/
def hasExpression (d : Descriptor) : Bool :=
  d.keyColumns.any fun c => match c.ref with
    | .expression => true
    | .column _ => false

/-- Whether this descriptor falls within the restricted scope of the
    existing `Integrity.IndexDef` and its proof obligations. -/
def inRestrictedScope (d : Descriptor) : Bool :=
  d.origin == .explicit &&
  !d.isPartial &&
  !d.hasExpression &&
  !d.hasDescending &&
  !d.hasNonBinaryCollation &&
  d.storage == .secondaryRowid

/-- Project to the restricted `IndexDef` when in scope. Returns `none`
    for indexes that use features outside the restricted domain. -/
def toRestricted? (d : Descriptor) : Option IndexDef :=
  if d.inRestrictedScope then
    let cols := d.keyColumns.filterMap fun c =>
      match c.ref with
      | .column i => some i
      | .expression => none
    some ⟨d.name, d.table, cols, d.unique⟩
  else
    none

/-! ## Record splitting: key vs locator -/

/-- An index record split into its key portion and its row-locator
    (tail) portion. Polymorphic in the value type so that callers at
    different layers (physical `CellPayload` fields, logical `Value`,
    etc.) can use the same split.

    The key fields are the values at positions where `isKey = true` in
    `index_xinfo` order; the locator fields are where `isKey = false`.
    For a rowid-table secondary index the locator is a single rowid;
    for a WITHOUT ROWID secondary index it is the PK column values. -/
structure IndexEntry (α : Type) where
  key     : List α
  locator : List α
  deriving DecidableEq, Repr

/-- Split a decoded record's fields into key and locator portions
    according to the descriptor's `isKey` flags. Returns `none` when
    the record has fewer fields than the descriptor has columns (the
    record is too short to split).

    The fields list is zipped positionally with `Descriptor.columns`:
    field `i` corresponds to `columns[i]`. -/
def splitRecord {α : Type} (d : Descriptor) (fields : List α) : Option (IndexEntry α) :=
  if fields.length < d.columns.length then none
  else
    let pairs := d.columns.zip (fields.take d.columns.length)
    let key     := pairs.filterMap fun (col, v) => if col.isKey then some v else none
    let locator := pairs.filterMap fun (col, v) => if !col.isKey then some v else none
    some ⟨key, locator⟩

/-- The number of key fields the descriptor expects. -/
def keyArity (d : Descriptor) : Nat := d.keyColumns.length

/-- The number of locator (tail) fields the descriptor expects. -/
def locatorArity (d : Descriptor) : Nat := d.tailColumns.length

end Descriptor

/-! ## Virtual-table family classification -/

/-- The families of virtual-table modules with module-specific indexing
    that the formalization inventories. Modules outside this enumeration
    either have trivial `xBestIndex` (table-valued functions, pragma
    wrappers) or are loadable extensions outside the default build.

    See `docs/sqlite/index-coverage-matrix.md`, section 4 for the full
    extension-boundary rationale. -/
inductive VirtualFamily where
  /-- FTS5 full-text search. Shadow tables: `_data`, `_idx` (WITHOUT
      ROWID), `_content`, `_docsize`, `_config` (WITHOUT ROWID). -/
  | fts5
  /-- FTS3 full-text search (legacy). Shadow tables: `_content`,
      `_segments`, `_segdir` (composite PK). -/
  | fts3
  /-- FTS4 full-text search (FTS3 extension). Shadow tables: adds
      `_stat`, `_docsize` to FTS3 set. -/
  | fts4
  /-- R*Tree spatial index. Shadow tables: `_node`, `_parent`,
      `_rowid`. -/
  | rtree
  /-- Geopoly (R*Tree extension with polygon storage). Same shadow
      tables as R*Tree. -/
  | geopoly
  deriving DecidableEq, Repr

/-- The names of shadow tables that a virtual-table family creates,
    given the virtual table's name. -/
def VirtualFamily.shadowSuffixes : VirtualFamily → List String
  | .fts5   => ["_data", "_idx", "_content", "_docsize", "_config"]
  | .fts3   => ["_content", "_segments", "_segdir"]
  | .fts4   => ["_content", "_segments", "_segdir", "_stat", "_docsize"]
  | .rtree  => ["_node", "_parent", "_rowid"]
  | .geopoly => ["_node", "_parent", "_rowid"]

def VirtualFamily.shadowTableNames (family : VirtualFamily) (vtabName : String) : List String :=
  family.shadowSuffixes.map (vtabName ++ ·)

/-! ## Access-path annotations (planner, not storage) -/

/-- Query-planner access paths that may use an index. These are transient
    runtime decisions, not persistent storage structures. Included for
    completeness of the coverage matrix; they do not affect the file format
    or integrity checks. -/
inductive AccessPath where
  /-- The query reads only columns present in the index (key + tail),
      so the planner skips the table-data lookup. -/
  | covering
  /-- The planner builds a transient B-tree for a subquery or join when
      no suitable persistent index exists. -/
  | automatic
  /-- A temporary B-tree for ORDER BY or GROUP BY that cannot use an
      existing index. -/
  | tempSort
  /-- A temporary B-tree for `IN (subquery)`, materialized CTEs or
      compound SELECTs. -/
  | ephemeral
  /-- Multiple index scans merged for `OR` conditions. -/
  | multiIndexOr
  deriving DecidableEq, Repr

end Silmaril.Formats.Sqlite.Integrity.Index
