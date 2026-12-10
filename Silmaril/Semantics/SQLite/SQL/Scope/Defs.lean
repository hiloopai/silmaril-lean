module

public import Silmaril.Semantics.SQLite.SQL.Statement.Defs

/-! # Scope bundles and AST-level widening/narrowing

A `Scope` bundles the type parameters that characterize a SQL scope level.
Three canonical scopes are provided:

| Scope | `Ref` | `TableRef` | Column qualification |
|-------|-------|------------|---------------------|
| `Scope.table` | `col` | `tbl` | Bare column names |
| `Scope.database` | `TableQual tbl col` | `tbl` | Optional `table.col` |
| `Scope.multi` | `DbQual db tbl col` | `DbTableRef db tbl` | Optional `db.table.col` |

Widening embeds a narrower scope's types into a wider scope's types. Narrowing
projects wider to narrower, failing when wider qualification is used.

**AST-level widening/narrowing** is provided via re-parameterization: given
a widening function `f : Ref₁ → Ref₂`, the syntax types instantiated at
`Ref₁` can be re-interpreted at `Ref₂`. The name-level embeddings compose
into AST-level embeddings. Full AST map traversals (structural rename) are
planned for a follow-up increment. -/

@[expose] public section

namespace Silmaril.SQLite.SQL

-- ============================================================
-- § 1. Scope bundle
-- ============================================================

/-- A scope level determines the column-reference, table-reference, and
unqualified-column-name types for a SQL AST. -/
structure Scope where
  /-- Column reference type (how columns appear in expressions). -/
  Ref : Type
  /-- Table reference type (how tables appear in FROM, INSERT target, etc.). -/
  TableRef : Type
  /-- Unqualified column name type (for INSERT columns, UPDATE SET targets,
  column definitions). Typically the same as the base column name type. -/
  ColName : Type

-- ============================================================
-- § 2. Canonical scope constructors
-- ============================================================

namespace Scope

/-- **Table scope:** column references are bare names. Queries reference a
single table (or a known fixed schema). Column references in expressions
cannot be table-qualified; this is a structural guarantee. -/
def table (col tbl : Type) : Scope := ⟨col, tbl, col⟩

/-- **Database scope:** column references may be table-qualified.
Table references are plain names (no database qualification). This is the
standard scope for queries within a single SQLite database. -/
def database (tbl col : Type) : Scope := ⟨TableQual tbl col, tbl, col⟩

/-- **Multi-database scope:** column references may be database-and-table-
qualified. Table references may be database-qualified. This is the scope
for queries using `ATTACH`ed databases. -/
def multi (db tbl col : Type) : Scope :=
  ⟨DbQual db tbl col, DbTableRef db tbl, col⟩

-- ============================================================
-- § 3. Canonical String scopes
-- ============================================================

/-- Table scope with `String` names. -/
abbrev tableStr := table String String

/-- Database scope with `String` names. -/
abbrev databaseStr := database String String

/-- Multi-database scope with `String` names. -/
abbrev multiStr := multi String String String

end Scope

-- ============================================================
-- § 4. Scope widening (Ref and TableRef embeddings)
-- ============================================================

/-- Column-reference widening from table to database scope. -/
def Scope.widenRefTableToDb (tbl col : Type) : col → TableQual tbl col :=
  embedColToTableQual

/-- Column-reference widening from database to multi-database scope. -/
def Scope.widenRefDbToMulti (db tbl col : Type) :
    TableQual tbl col → DbQual db tbl col :=
  embedTableQualToDbQual

/-- Column-reference widening from table to multi-database scope. -/
def Scope.widenRefTableToMulti (db tbl col : Type) : col → DbQual db tbl col :=
  embedColToDbQual

/-- Table-reference widening from database to multi-database scope. -/
def Scope.widenTableRefDbToMulti (db tbl : Type) : tbl → DbTableRef db tbl :=
  embedTableToDbTableRef

-- ============================================================
-- § 5. Scope narrowing (checked Ref and TableRef projections)
-- ============================================================

variable {db tbl col : Type}

/-- Narrow database-scope column references to table scope.
Fails if any reference is table-qualified. -/
def Scope.narrowRefDbToTable : TableQual tbl col → Option col :=
  TableQual.toCol?

/-- Narrow multi-database-scope column references to database scope.
Fails if any reference is database-qualified. -/
def Scope.narrowRefMultiToDb : DbQual db tbl col → Option (TableQual tbl col) :=
  DbQual.toTableQual?

/-- Narrow multi-database-scope column references to table scope.
Fails if any qualification is present. -/
def Scope.narrowRefMultiToTable : DbQual db tbl col → Option col :=
  DbQual.toCol?

/-- Narrow multi-database-scope table references to database scope.
Fails if the table is database-qualified. -/
def Scope.narrowTableRefMultiToDb : DbTableRef db tbl → Option tbl :=
  DbTableRef.toCurrent?

/-- Narrow multi-database column references to database scope, resolving
references to `targetDb` as local. -/
def Scope.narrowRefToDb? [DecidableEq db] (targetDb : db) :
    DbQual db tbl col → Option (TableQual tbl col) :=
  DbQual.projectToDb? targetDb

/-- Narrow multi-database table references, resolving references to
`targetDb` as local. -/
def Scope.narrowTableRefToLocal? [DecidableEq db] (targetDb : db) :
    DbTableRef db tbl → Option tbl :=
  DbTableRef.projectToLocal? targetDb

-- ============================================================
-- § 6. Type-level AST re-parameterization
-- ============================================================

/-- An `Expr` at table scope can be viewed as an `Expr` at database scope
by embedding bare column names as unqualified `TableQual` references. This
is a type-level statement; the structural traversal (applying the embedding
to every `Ref` position) is deferred to the full AST map in a follow-up. -/
example (col tbl : Type) :
    (col → TableQual tbl col) := Scope.widenRefTableToDb tbl col

/-- A `Select` at database scope (with `String` symbols, `Nat` parameter slots)
is compatible with the compiler pipeline's `AST` parameter when the pipeline is
instantiated with the matching scope. The symbol parameters (`Fn`, `Agg`,
`Collation`) and the parameter dimension (`Param`) are orthogonal to the scope
level and can be independently specialized. -/
example : Type := SelectStr

end Silmaril.SQLite.SQL
