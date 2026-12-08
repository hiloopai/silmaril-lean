module

public import Silmaril.Semantics.SQLite.Relational.Catalog.Defs

/-!
# Syntactic resource access maps

Syntax-independent algebra for the databases, tables and columns a SQL
statement touches, reads or writes.  This module defines the core types
(`AccessMap`, `ColumnAccess`, `Renaming`, etc.) and generic builders.
It does **not** contain a syntax traversal or AST walker; concrete
extraction adapters that walk a scoped AST belong in separate modules
(canonical scoped AST: task d3260f81; tiny SELECT: task 92b08832).

## What is here

1. **Core algebra** (§ 1–5): qualified identities, column-level access
   distinctions, table-level read/write tracking, access maps with union
   and transport along renamings.
2. **Soundness predicates** (§ 7): `Overapproximates` and `Frames` define
   the contract between a syntactic access map and actual runtime access.
   Only the vacuous `empty_frames` instance is proved in `Thms.lean`;
   a concrete frame theorem on the tiny SELECT fragment requires
   connecting to the evaluator and is deferred.
3. **Generic builders** (§ 8–9): combinators like `selectColumns`,
   `insertColumns`, `updateAccess` etc. that construct access maps from
   **pre-resolved inputs** (column name lists, table names).  The caller
   is trusted to supply correct resolved names; these builders do not
   inspect or traverse any AST.  `ofPointRead` hardcodes the shape of
   the existing point-read `SELECT column FROM table WHERE rowid = ?1`
   and `ofCatalogNames` bridges to the catalog executor's `Names` type.

## What is not here

- **No syntax traversal:** there is no walk over a SQL AST.  Adapters
  that extract an `AccessMap` from a canonical scoped AST will be
  separate modules once task d3260f81 delivers the AST.
- **No concrete frame theorem:** the `Frames` predicate is defined but
  only proved vacuously (`empty_frames`).  A non-trivial instance
  relating `ofPointRead` to the evaluator's actual access is future work,
  pending the concrete evaluator (task 92b08832).
- **No symbol footprint:** function, operator and collation dependencies
  are tracked in a sibling module (`Access/Symbol/`), independently
  mergeable.

## Qualified identities

A `QualifiedColumn` names a column inside a table inside a database.
`QualifiedTable` names a table (possibly with a database qualifier).
Binders and aliases (`AS` names) are kept separate from physical identities
through a `Scoped` that pairs the physical identity with optional alias
information and provenance.

## Column-level access

`ColumnAccess` distinguishes **explicit** named columns from
`wildcard` (`*` / `table.*`), `rowset` (row-level existence: `INSERT`,
`DELETE`, `EXISTS`), `schema` (DDL / `ALTER TABLE`) and `unknown`
(dynamic SQL, opaque expressions).  Non-column accesses must not be
silently flattened to an empty table-level footprint.

## Read and write sets

`TableAccess` carries independently tracked `reads` and `writes` for one
physical table, each a `ColumnSet`.  `AccessMap` is a function from
physical table identity to `TableAccess`, with `touch` as the join
(`reads ∪ writes`).

## Renaming and transport

A `ColumnRenaming` maps old column names to new column names inside a
table.  A `TableRenaming` maps old `(database, table)` pairs to new ones.
`AccessMap.transport` sends an access map along a safe renaming (injective
on the support).

## Assumptions and limits

These access maps describe the **syntactic resolved footprint**: the
databases, tables and columns mentioned in a statement after name
resolution (alias expansion, schema lookup).  For dynamic SQL, opaque
UDFs, triggers, cascades, views and planner/physical VFS effects, the
maps conservatively overapproximate (`ColumnAccess.unknown`).  Exact
physical footprint would require runtime instrumentation.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Access

-- ============================================================
-- § 1. Qualified identities
-- ============================================================

/-- A physical table identity: database and table name. -/
structure QualifiedTable where
  database : String
  table : String
  deriving DecidableEq, Repr, Hashable

/-- A physical column identity: database, table, column name.
    All names are in their resolved (normalized) form. -/
structure QualifiedColumn where
  database : String
  table : String
  column : String
  deriving DecidableEq, Repr, Hashable

def QualifiedColumn.qualifiedTable (col : QualifiedColumn) : QualifiedTable :=
  ⟨col.database, col.table⟩

/-- Provenance of a name reference in a SQL statement. -/
inductive NameProvenance where
  /-- Direct reference to a physical name. -/
  | physical
  /-- Reference through an alias (`AS`). The alias string is recorded. -/
  | alias (aliasName : String)
  /-- Reference through a binder (e.g., correlation name in a subquery). -/
  | binder (binderName : String)
  deriving DecidableEq, Repr

/-- A scope entry pairs a physical identity with its provenance in the
    statement.  The same physical column may appear multiple times with
    different provenance (e.g., once directly, once through an alias). -/
structure Scoped (α : Type) where
  identity : α
  provenance : NameProvenance := .physical
  deriving DecidableEq, Repr

-- ============================================================
-- § 2. Column-level access distinctions
-- ============================================================

/-- What kind of column-level access a statement performs on a table.
    Non-column accesses (row-level, schema-level) are explicitly tracked
    to prevent silent flattening to an empty column set. -/
inductive ColumnAccess where
  /-- Named column explicitly mentioned in the statement. -/
  | explicit (column : String)
  /-- Wildcard expansion: `*` or `table.*`. -/
  | wildcard
  /-- Row-level existence access without naming specific columns:
      `INSERT` (new row), `DELETE` (row removal), `EXISTS` (probe). -/
  | rowset
  /-- Schema/catalog-level access: `CREATE TABLE`, `ALTER TABLE`,
      `DROP TABLE`, etc. -/
  | schema
  /-- Unknown or unresolvable access: dynamic SQL, opaque UDFs,
      unresolvable expressions.  Conservative overapproximation. -/
  | unknown (reason : String)
  deriving DecidableEq, Repr

/-- A set of column-level accesses on a single table.  Represented as a
    list (preserving order of occurrence in the statement) with
    membership defined by `DecidableEq`. -/
structure ColumnSet where
  accesses : List ColumnAccess
  deriving DecidableEq, Repr

namespace ColumnSet

def empty : ColumnSet := ⟨[]⟩

def singleton (a : ColumnAccess) : ColumnSet := ⟨[a]⟩

/-- Union of two column sets (concatenation, preserving both sides). -/
def union (s₁ s₂ : ColumnSet) : ColumnSet := ⟨s₁.accesses ++ s₂.accesses⟩

instance : Append ColumnSet := ⟨union⟩

def isEmpty (s : ColumnSet) : Bool := s.accesses.isEmpty

/-- Whether the set contains any explicit column access. -/
def hasExplicit (s : ColumnSet) : Bool :=
  s.accesses.any fun | .explicit _ => true | _ => false

/-- Whether the set contains a wildcard. -/
def hasWildcard (s : ColumnSet) : Bool :=
  s.accesses.any fun | .wildcard => true | _ => false

/-- Whether the set contains any non-column access (rowset, schema, unknown). -/
def hasNonColumn (s : ColumnSet) : Bool :=
  s.accesses.any fun
    | .rowset | .schema | .unknown _ => true
    | _ => false

/-- Extract the explicitly named columns. -/
def explicitColumns (s : ColumnSet) : List String :=
  s.accesses.filterMap fun | .explicit c => some c | _ => none

/-- Membership: a column access is in the set. -/
def mem (a : ColumnAccess) (s : ColumnSet) : Prop := a ∈ s.accesses

instance : Membership ColumnAccess ColumnSet := ⟨ColumnSet.mem⟩

instance (a : ColumnAccess) (s : ColumnSet) : Decidable (a ∈ s) :=
  inferInstanceAs (Decidable (a ∈ s.accesses))

end ColumnSet

-- ============================================================
-- § 3. Table-level access: independent read and write tracking
-- ============================================================

/-- Column-level reads and writes for a single physical table, tracked
    independently.  `touch` is the union. -/
structure TableAccess where
  reads : ColumnSet
  writes : ColumnSet
  deriving DecidableEq, Repr

namespace TableAccess

def empty : TableAccess := ⟨.empty, .empty⟩

/-- All accessed columns (read or written). -/
def touch (ta : TableAccess) : ColumnSet := ta.reads ++ ta.writes

/-- Union of two table access records. -/
def union (a b : TableAccess) : TableAccess :=
  ⟨a.reads ++ b.reads, a.writes ++ b.writes⟩

instance : Append TableAccess := ⟨union⟩

def isEmpty (ta : TableAccess) : Bool := ta.reads.isEmpty && ta.writes.isEmpty

/-- A read-only table access. -/
def readOnly (cols : ColumnSet) : TableAccess := ⟨cols, .empty⟩

/-- A write-only table access. -/
def writeOnly (cols : ColumnSet) : TableAccess := ⟨.empty, cols⟩

/-- Table access with the same columns in both reads and writes
    (e.g., `UPDATE t SET c = c + 1` reads and writes `c`). -/
def readWrite (cols : ColumnSet) : TableAccess := ⟨cols, cols⟩

end TableAccess

-- ============================================================
-- § 4. Access maps: physical table → table access
-- ============================================================

/-- A syntactic resource access map: for each physical table, what columns
    are read and written.  The function returns `TableAccess.empty` for
    tables not mentioned.

    This is a resolved map: aliases and binders have already been expanded
    to physical identities.  The `Scoped` provenance is available in the
    extraction adapter but not carried in the map itself. -/
structure AccessMap where
  /-- The physical tables with non-empty access.  This finite support
      set enables enumeration. -/
  tables : List QualifiedTable
  /-- The access record for a given table. -/
  access : QualifiedTable → TableAccess

namespace AccessMap

/-- The empty access map: no tables touched. -/
def empty : AccessMap where
  tables := []
  access := fun _ => .empty

/-- Access map for a single table. -/
def ofTable (t : QualifiedTable) (ta : TableAccess) : AccessMap where
  tables := [t]
  access := fun t' => if t' == t then ta else .empty

/-- Union of two access maps. -/
def union (m₁ m₂ : AccessMap) : AccessMap where
  tables := (m₁.tables ++ m₂.tables).dedup
  access := fun t => m₁.access t ++ m₂.access t

instance : Append AccessMap := ⟨union⟩

/-- All tables touched (read or written) by the map. -/
def touchedTables (m : AccessMap) : List QualifiedTable := m.tables

/-- All columns read from a specific table. -/
def readsOf (m : AccessMap) (t : QualifiedTable) : ColumnSet := (m.access t).reads

/-- All columns written to a specific table. -/
def writesOf (m : AccessMap) (t : QualifiedTable) : ColumnSet := (m.access t).writes

/-- All columns touched (read or written) in a specific table. -/
def touchOf (m : AccessMap) (t : QualifiedTable) : ColumnSet := (m.access t).touch

/-- Whether the map is read-only: no table has writes. -/
def isReadOnly (m : AccessMap) : Bool :=
  m.tables.all fun t => (m.access t).writes.isEmpty

/-- Whether the map is write-only: no table has reads. -/
def isWriteOnly (m : AccessMap) : Bool :=
  m.tables.all fun t => (m.access t).reads.isEmpty

end AccessMap

-- ============================================================
-- § 5. Renamings and transport
-- ============================================================

/-- A column renaming within a single table: maps old column names to new
    column names.  Must be injective on the support to be safe. -/
structure ColumnRenaming where
  rename : String → String

/-- A table renaming: maps old `(database, table)` pairs to new ones. -/
structure TableRenaming where
  rename : QualifiedTable → QualifiedTable

/-- A combined renaming: tables and their columns. -/
structure Renaming where
  tableRenaming : TableRenaming
  columnRenaming : QualifiedTable → ColumnRenaming

namespace Renaming

/-- The identity renaming. -/
def id : Renaming where
  tableRenaming := ⟨_root_.id⟩
  columnRenaming := fun _ => ⟨_root_.id⟩

/-- Composition of two renamings. -/
def comp (r₁ r₂ : Renaming) : Renaming where
  tableRenaming := ⟨r₁.tableRenaming.rename ∘ r₂.tableRenaming.rename⟩
  columnRenaming := fun t =>
    ⟨(r₁.columnRenaming (r₂.tableRenaming.rename t)).rename ∘
     (r₂.columnRenaming t).rename⟩

end Renaming

/-- Apply a column renaming to a single column access. -/
def ColumnAccess.transport (r : ColumnRenaming) : ColumnAccess → ColumnAccess
  | .explicit c => .explicit (r.rename c)
  | .wildcard => .wildcard
  | .rowset => .rowset
  | .schema => .schema
  | .unknown reason => .unknown reason

/-- Apply a column renaming to a column set. -/
def ColumnSet.transport (r : ColumnRenaming) (s : ColumnSet) : ColumnSet :=
  ⟨s.accesses.map (ColumnAccess.transport r)⟩

/-- Apply a column renaming to table access. -/
def TableAccess.transport (r : ColumnRenaming) (ta : TableAccess) : TableAccess :=
  ⟨ta.reads.transport r, ta.writes.transport r⟩

/-- Transport an access map along a renaming.  Each table's physical
    identity changes by `tableRenaming`, and its columns change by the
    table-specific `columnRenaming`. -/
def AccessMap.transport (m : AccessMap) (r : Renaming) : AccessMap where
  tables := m.tables.map r.tableRenaming.rename
  access := fun t' =>
    -- Find the original table (preimage under the renaming)
    match m.tables.find? (fun t => r.tableRenaming.rename t == t') with
    | some t => (m.access t).transport (r.columnRenaming t)
    | none => .empty

-- ============================================================
-- § 6. Statement classification
-- ============================================================

/-- Classification of a SQL statement by its resource access pattern.
    Syntax-independent: a concrete AST extraction adapter (future work)
    would produce one of these paired with its `AccessMap`. -/
inductive StatementKind where
  /-- `SELECT` (including subqueries): read-only on source tables. -/
  | select
  /-- `INSERT`: writes target table, may read from source (`INSERT INTO ... SELECT ...`). -/
  | insert
  /-- `UPDATE`: writes target columns, reads RHS expressions and predicate columns. -/
  | update
  /-- `DELETE`: row-level write on target table, reads predicate columns. -/
  | delete
  /-- DDL: `CREATE TABLE`, `ALTER TABLE`, `DROP TABLE`, etc. Schema-level access. -/
  | ddl
  /-- Transaction control: `BEGIN`, `COMMIT`, `ROLLBACK`. No table access. -/
  | transaction
  /-- Other / unsupported. -/
  | other (description : String)
  deriving DecidableEq, Repr

/-- A classified statement: its kind and its resolved access map. -/
structure ClassifiedAccess where
  kind : StatementKind
  accessMap : AccessMap

-- ============================================================
-- § 7. Framing and soundness predicates
-- ============================================================

/-- A predicate asserting that an access map is a sound overapproximation
    of the actual resources a statement touches.  Parameterized by a
    "ground truth" access function.

    `Overapproximates actual m` holds when every resource that `actual`
    says is read is also marked as read in `m`, and every resource that
    `actual` says is written is also marked as written in `m`. -/
def AccessMap.Overapproximates
    (actual : QualifiedTable → TableAccess) (m : AccessMap) : Prop :=
  (∀ t, ∀ a ∈ (actual t).reads, a ∈ (m.access t).reads) ∧
  (∀ t, ∀ a ∈ (actual t).writes, a ∈ (m.access t).writes)

/-- Frame property: if a statement's access map has empty access for a
    table, then the actual access to that table must also be empty. -/
def AccessMap.Frames (m : AccessMap)
    (actual : QualifiedTable → TableAccess) (t : QualifiedTable) : Prop :=
  m.Overapproximates actual →
    (m.access t).isEmpty → (actual t).isEmpty

-- ============================================================
-- § 8. Point-read shape helper
--
-- These are NOT syntax traversals: `ofPointRead` hardcodes the
-- access shape of the existing point-read statement kind
-- (`SELECT column FROM table WHERE rowid = ?1`), and
-- `ofCatalogNames` bridges to the catalog executor's `Names` type.
-- A proper extraction adapter walking a scoped AST is future work.
-- ============================================================

/-- Construct the access map for the point-read statement shape:
    `SELECT column FROM table WHERE rowid = ?1`.  Reads one explicit
    column and marks rowset access for the rowid predicate.
    This hardcodes the known shape; it does not inspect an AST. -/
def ofPointRead (database table column : String) : AccessMap where
  tables := [⟨database, table⟩]
  access := fun t' =>
    if t' == ⟨database, table⟩
    then .readOnly ⟨[.explicit column, .rowset]⟩
    else .empty

/-- Convenience: construct the point-read access map from the existing
    `Names` type used by the catalog executor, with an explicit database
    qualifier.  Delegates to `ofPointRead`. -/
def ofCatalogNames (database : String)
    (names : Silmaril.SQLite.Relational.CatalogExecutor.Names) : AccessMap :=
  ofPointRead database names.table names.column

-- ============================================================
-- § 9. Generic access builders (inputs trusted)
--
-- These combinators construct access maps from pre-resolved column
-- and table names.  The caller is responsible for supplying correct
-- resolved names; the builders do not inspect or traverse any AST.
-- They cover the access shapes of SELECT, INSERT, UPDATE, DELETE,
-- DDL, and opaque/dynamic SQL, but do NOT constitute a complete
-- syntax traversal—that is a separate extraction adapter.
-- ============================================================

/-- Build an access map for a simple `SELECT col₁, col₂, ... FROM table`. -/
def selectColumns (database table : String) (columns : List String) : AccessMap :=
  .ofTable ⟨database, table⟩ (.readOnly ⟨columns.map .explicit⟩)

/-- Build an access map for `SELECT * FROM table`. -/
def selectWildcard (database table : String) : AccessMap :=
  .ofTable ⟨database, table⟩ (.readOnly ⟨[.wildcard]⟩)

/-- Build an access map for `INSERT INTO table (col₁, ...) VALUES ...`.
    The target table gets writes on the named columns plus a rowset write.
    If `fromSelect` is provided, those are additional read accesses. -/
def insertColumns (database table : String) (columns : List String)
    (fromSelect : AccessMap := .empty) : AccessMap :=
  .ofTable ⟨database, table⟩ (.writeOnly ⟨.rowset :: columns.map .explicit⟩) ++ fromSelect

/-- Build an access map for `UPDATE table SET col₁ = e₁, ... WHERE pred`.
    The target table gets writes on the SET columns and reads on the
    RHS expression columns and predicate columns. -/
def updateAccess (database table : String)
    (writeColumns readColumns : List String) : AccessMap :=
  .ofTable ⟨database, table⟩ ⟨⟨readColumns.map .explicit⟩, ⟨writeColumns.map .explicit⟩⟩

/-- Build an access map for `DELETE FROM table WHERE pred`.
    The target table gets a rowset write and reads on predicate columns. -/
def deleteAccess (database table : String) (predicateColumns : List String) : AccessMap :=
  .ofTable ⟨database, table⟩ ⟨⟨predicateColumns.map .explicit⟩, ⟨[.rowset]⟩⟩

/-- Build an access map for DDL statements (CREATE/ALTER/DROP TABLE).
    Schema-level access on the target table. -/
def ddlAccess (database table : String) : AccessMap :=
  .ofTable ⟨database, table⟩ (.writeOnly ⟨[.schema]⟩)

/-- Conservative overapproximation for dynamic SQL, opaque UDFs, triggers,
    cascades, views, and planner/physical VFS effects.  Marks every
    mentioned table with `unknown`. -/
def opaqueAccess (database table : String) (reason : String) : AccessMap :=
  .ofTable ⟨database, table⟩ ⟨⟨[.unknown reason]⟩, ⟨[.unknown reason]⟩⟩

end Silmaril.SQLite.Relational.Access
