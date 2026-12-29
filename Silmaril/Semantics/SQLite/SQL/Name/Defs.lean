module

/-! # Qualified SQL name types

Independently parametric qualified column and table references for multi-scope
SQL ASTs. Each scope level has a structural type preventing overqualification:

- **Table scope:** column references are bare names (`col`); table references
  are plain names (`tbl`).
- **Database scope:** column references may be table-qualified (`TableQual tbl col`);
  table references are plain names (`tbl`).
- **Multi-database scope:** column references may be database-and-table-qualified
  (`DbQual db tbl col`); table references may be database-qualified
  (`DbTableRef db tbl`).

Rename/map operations are provided for each component (database, table, column)
independently, plus a combined `map`. Widening embeds narrower scopes into wider
ones; checked narrowing projects wider scopes to narrower ones when no wider
qualification appears. -/

@[expose] public section

namespace Silmaril.SQLite.SQL

-- ============================================================
-- § 1. Qualified column references
-- ============================================================

/-- Column reference optionally qualified by a table name.
Used as `Ref` in single-database scope: `column` or `table.column`. -/
inductive TableQual (tbl col : Type) where
  /-- Unqualified column reference. -/
  | col (name : col)
  /-- Table-qualified column reference: `table.column`. -/
  | qual (table : tbl) (column : col)
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

/-- Column reference optionally qualified by database and table names.
Used as `Ref` in multi-database scope: `column`, `table.column`,
or `database.table.column`. -/
inductive DbQual (db tbl col : Type) where
  /-- Unqualified column reference. -/
  | col (name : col)
  /-- Table-qualified column reference: `table.column`. -/
  | tableQual (table : tbl) (column : col)
  /-- Fully qualified column reference: `database.table.column`. -/
  | dbQual (database : db) (table : tbl) (column : col)
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

-- ============================================================
-- § 2. Qualified table references
-- ============================================================

/-- Table reference optionally qualified by a database name.
Used as `TableRef` in multi-database scope. -/
inductive DbTableRef (db tbl : Type) where
  /-- Table in the current (default) database. -/
  | current (table : tbl)
  /-- Table in an attached database: `database.table`. -/
  | attached (database : db) (table : tbl)
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

-- ============================================================
-- § 3. String specializations
-- ============================================================

/-- `TableQual` with `String` names (the common concrete case). -/
abbrev TableQualStr := TableQual String String

/-- `DbQual` with `String` names. -/
abbrev DbQualStr := DbQual String String String

/-- `DbTableRef` with `String` names. -/
abbrev DbTableRefStr := DbTableRef String String

-- ============================================================
-- § 4. Accessors and map operations
-- ============================================================

namespace TableQual

variable {tbl tbl₁ tbl₂ col col₁ col₂ : Type}

/-- The column name, discarding any table qualification. -/
def column : TableQual tbl col → col
  | .col c => c
  | .qual _ c => c

/-- The table name, if qualified. -/
def table? : TableQual tbl col → Option tbl
  | .col _ => none
  | .qual t _ => some t

/-- Map the table component. -/
def mapTable (f : tbl₁ → tbl₂) : TableQual tbl₁ col → TableQual tbl₂ col
  | .col c => .col c
  | .qual t c => .qual (f t) c

/-- Map the column component. -/
def mapCol (f : col₁ → col₂) : TableQual tbl col₁ → TableQual tbl col₂
  | .col c => .col (f c)
  | .qual t c => .qual t (f c)

/-- Map both components simultaneously. -/
def map (ft : tbl₁ → tbl₂) (fc : col₁ → col₂) : TableQual tbl₁ col₁ → TableQual tbl₂ col₂
  | .col c => .col (fc c)
  | .qual t c => .qual (ft t) (fc c)

end TableQual

namespace DbQual

variable {db db₁ db₂ tbl tbl₁ tbl₂ col col₁ col₂ : Type}

/-- The column name, discarding all qualification. -/
def column : DbQual db tbl col → col
  | .col c => c
  | .tableQual _ c => c
  | .dbQual _ _ c => c

/-- The table name, if present. -/
def table? : DbQual db tbl col → Option tbl
  | .col _ => none
  | .tableQual t _ => some t
  | .dbQual _ t _ => some t

/-- The database name, if present. -/
def database? : DbQual db tbl col → Option db
  | .col _ => none
  | .tableQual _ _ => none
  | .dbQual d _ _ => some d

/-- Map the database component. -/
def mapDb (f : db₁ → db₂) : DbQual db₁ tbl col → DbQual db₂ tbl col
  | .col c => .col c
  | .tableQual t c => .tableQual t c
  | .dbQual d t c => .dbQual (f d) t c

/-- Map the table component. -/
def mapTable (f : tbl₁ → tbl₂) : DbQual db tbl₁ col → DbQual db tbl₂ col
  | .col c => .col c
  | .tableQual t c => .tableQual (f t) c
  | .dbQual d t c => .dbQual d (f t) c

/-- Map the column component. -/
def mapCol (f : col₁ → col₂) : DbQual db tbl col₁ → DbQual db tbl col₂
  | .col c => .col (f c)
  | .tableQual t c => .tableQual t (f c)
  | .dbQual d t c => .dbQual d t (f c)

/-- Map all three components simultaneously. -/
def map (fd : db₁ → db₂) (ft : tbl₁ → tbl₂) (fc : col₁ → col₂) :
    DbQual db₁ tbl₁ col₁ → DbQual db₂ tbl₂ col₂
  | .col c => .col (fc c)
  | .tableQual t c => .tableQual (ft t) (fc c)
  | .dbQual d t c => .dbQual (fd d) (ft t) (fc c)

end DbQual

namespace DbTableRef

variable {db db₁ db₂ tbl tbl₁ tbl₂ : Type}

/-- The table name, discarding database qualification. -/
def table : DbTableRef db tbl → tbl
  | .current t => t
  | .attached _ t => t

/-- The database name, if qualified. -/
def database? : DbTableRef db tbl → Option db
  | .current _ => none
  | .attached d _ => some d

/-- Map the database component. -/
def mapDb (f : db₁ → db₂) : DbTableRef db₁ tbl → DbTableRef db₂ tbl
  | .current t => .current t
  | .attached d t => .attached (f d) t

/-- Map the table component. -/
def mapTable (f : tbl₁ → tbl₂) : DbTableRef db tbl₁ → DbTableRef db tbl₂
  | .current t => .current (f t)
  | .attached d t => .attached d (f t)

/-- Map both components simultaneously. -/
def map (fd : db₁ → db₂) (ft : tbl₁ → tbl₂) : DbTableRef db₁ tbl₁ → DbTableRef db₂ tbl₂
  | .current t => .current (ft t)
  | .attached d t => .attached (fd d) (ft t)

end DbTableRef

-- ============================================================
-- § 5. Widening (embedding narrower scope into wider)
-- ============================================================

variable {db tbl col : Type}

/-- Embed an unqualified column name into `TableQual` (as unqualified). -/
def embedColToTableQual (c : col) : TableQual tbl col := .col c

/-- Embed a `TableQual` reference into `DbQual` (preserving qualification level). -/
def embedTableQualToDbQual : TableQual tbl col → DbQual db tbl col
  | .col c => .col c
  | .qual t c => .tableQual t c

/-- Embed an unqualified column name directly into `DbQual`. -/
def embedColToDbQual (c : col) : DbQual db tbl col := .col c

/-- Embed a plain table name into `DbTableRef` (as current database). -/
def embedTableToDbTableRef (t : tbl) : DbTableRef db tbl := .current t

-- ============================================================
-- § 6. Checked narrowing (projecting wider scope to narrower)
-- ============================================================

/-- Project `TableQual` to an unqualified column name.
Returns `none` if the reference is table-qualified. -/
def TableQual.toCol? : TableQual tbl col → Option col
  | .col c => some c
  | .qual _ _ => none

/-- Project `DbQual` to `TableQual`.
Returns `none` if the reference is database-qualified. -/
def DbQual.toTableQual? : DbQual db tbl col → Option (TableQual tbl col)
  | .col c => some (.col c)
  | .tableQual t c => some (.qual t c)
  | .dbQual _ _ _ => none

/-- Project `DbQual` to an unqualified column name.
Returns `none` if any qualification is present. -/
def DbQual.toCol? : DbQual db tbl col → Option col
  | .col c => some c
  | _ => none

/-- Project `DbTableRef` to a plain table name.
Returns `none` if database-qualified. -/
def DbTableRef.toCurrent? : DbTableRef db tbl → Option tbl
  | .current t => some t
  | .attached _ _ => none

/-- Project `DbQual` to `TableQual`, resolving database qualification against
a fixed database. References naming a *different* database return `none`. -/
def DbQual.projectToDb? [DecidableEq db] (targetDb : db) :
    DbQual db tbl col → Option (TableQual tbl col)
  | .col c => some (.col c)
  | .tableQual t c => some (.qual t c)
  | .dbQual d t c => if d == targetDb then some (.qual t c) else none

/-- Project `DbTableRef` to a plain table, resolving against a fixed database. -/
def DbTableRef.projectToLocal? [DecidableEq db] (targetDb : db) :
    DbTableRef db tbl → Option tbl
  | .current t => some t
  | .attached d t => if d == targetDb then some t else none

end Silmaril.SQLite.SQL
