module

public import Silmaril.Semantics.SQLite.SQL.Syntax.Defs

/-! # SQL statement syntax

Full SQL statements wrapping the query language with DML (INSERT, UPDATE, DELETE),
limited DDL (CREATE TABLE, DROP TABLE), and multi-database operations
(ATTACH, DETACH). Parameterized by the same `Ref`, `TableRef`, `Fn`, `Agg` and
`Collation` as expressions and queries, plus `ColName` for unqualified column
names appearing in statement targets (INSERT column lists, UPDATE SET targets,
column definitions).

**Not yet modeled:** CREATE INDEX, CREATE VIEW, CREATE TRIGGER, ALTER TABLE,
REINDEX, ANALYZE, VACUUM, PRAGMA, SAVEPOINT/RELEASE. These are statement-language
extensions orthogonal to the core query grammar; see Coverage for the plan. -/

@[expose] public section

namespace Silmaril.SQLite.SQL

-- ============================================================
-- § 1. Statement components
-- ============================================================

/-- Source for an `INSERT` statement: explicit values or a subquery. -/
inductive InsertSource (Ref TableRef Fn Agg Collation : Type) where
  /-- `VALUES (row₁), (row₂), ...` — each row is a list of expressions. -/
  | values (rows : List (List (Expr Ref TableRef Fn Agg Collation)))
  /-- `INSERT ... SELECT ...`. -/
  | select (query : Select Ref TableRef Fn Agg Collation)
  /-- `DEFAULT VALUES`. -/
  | defaultValues

/-- Conflict resolution for `INSERT OR ...` / `UPDATE OR ...`. -/
inductive ConflictClause where
  | abort | rollback | fail | ignore | replace_
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

/-- A column assignment in an `UPDATE` SET clause: `column = expr`. -/
structure UpdateSet (Ref TableRef ColName Fn Agg Collation : Type) where
  column : ColName
  value : Expr Ref TableRef Fn Agg Collation

/-- A column definition in `CREATE TABLE`. -/
structure ColumnDef (ColName : Type) where
  name : ColName
  typeName : Option String
  notNull : Bool := false
  primaryKey : Bool := false
  unique : Bool := false
  defaultValue : Option String := none

/-- A table constraint in `CREATE TABLE`. -/
inductive TableConstraint (ColName : Type) where
  /-- `PRIMARY KEY (col, ...)`. -/
  | primaryKey (columns : List ColName)
  /-- `UNIQUE (col, ...)`. -/
  | unique (columns : List ColName)
  /-- `CHECK (expr)` — stored as text since it references columns within the
  new table's own scope, not the statement's outer scope. -/
  | check (exprText : String)
  /-- `FOREIGN KEY (col, ...) REFERENCES parent(col, ...)`. -/
  | foreignKey (columns : List ColName) (parentTable : String) (parentColumns : List String)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Transaction mode for `BEGIN`. -/
inductive TransactionMode where
  | deferred | immediate | exclusive
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

-- ============================================================
-- § 2. Statement type
-- ============================================================

/-- A complete SQL statement. Parameterized by:
- `Ref`: column-reference type (varies by scope)
- `TableRef`: table-reference type (varies by scope)
- `ColName`: unqualified column name type (for statement targets)
- `Fn`: scalar function name type (symbol dimension)
- `Agg`: aggregate function name type (symbol dimension)
- `Collation`: collation sequence name type (symbol dimension)

The `ext` parameter allows extension with additional statement forms
without modifying this type. Set to `Empty` to close the extension point. -/
inductive Statement (Ref TableRef ColName Fn Agg Collation : Type)
    (ext : Type := Empty) where
  -- DML
  /-- `SELECT ...`. -/
  | select (query : Select Ref TableRef Fn Agg Collation)
  /-- `INSERT [OR conflict] INTO table [(cols)] source`. -/
  | insert (conflict : Option ConflictClause) (target : TableRef)
           (columns : Option (List ColName))
           (source : InsertSource Ref TableRef Fn Agg Collation)
  /-- `UPDATE [OR conflict] table SET assignments WHERE condition`. -/
  | update (conflict : Option ConflictClause) (target : TableRef)
           (sets : List (UpdateSet Ref TableRef ColName Fn Agg Collation))
           (where_ : Option (Expr Ref TableRef Fn Agg Collation))
  /-- `DELETE FROM table WHERE condition`. -/
  | delete (target : TableRef)
           (where_ : Option (Expr Ref TableRef Fn Agg Collation))
  -- Transaction control
  /-- `BEGIN [DEFERRED|IMMEDIATE|EXCLUSIVE]`. -/
  | begin_ (mode : Option TransactionMode)
  /-- `COMMIT` / `END`. -/
  | commit
  /-- `ROLLBACK [TO savepoint]`. -/
  | rollback (savepoint : Option String)
  -- DDL (limited)
  /-- `CREATE TABLE [IF NOT EXISTS] name (columns, constraints)`. -/
  | createTable (ifNotExists : Bool) (name : TableRef)
                (columns : List (ColumnDef ColName))
                (constraints : List (TableConstraint ColName))
  /-- `DROP TABLE [IF EXISTS] name`. -/
  | dropTable (ifExists : Bool) (name : TableRef)
  -- Multi-database (ATTACH / DETACH are always at multi-db scope in
  -- practice, but are representable at any scope for completeness)
  /-- `ATTACH DATABASE expr AS name`. -/
  | attach (file : Expr Ref TableRef Fn Agg Collation) (name : String)
  /-- `DETACH DATABASE name`. -/
  | detach (name : String)
  -- Extension point
  /-- Additional statement forms. -/
  | extension (payload : ext)

-- ============================================================
-- § 3. String-specialized abbreviations
-- ============================================================

/-- Statement at database scope with `String` names, unresolved symbols. -/
abbrev StatementStr :=
  Statement (TableQual String String) String String String String String

/-- Statement at table scope with `String` names, unresolved symbols. -/
abbrev StatementTableStr := Statement String String String String String String

/-- Statement at multi-database scope with `String` names, unresolved symbols. -/
abbrev StatementMultiStr :=
  Statement (DbQual String String String) (DbTableRef String String) String String String String

-- ============================================================
-- § 4. SELECT embedding into Statement
-- ============================================================

variable {Ref TableRef ColName Fn Agg Collation : Type}

/-- Every `Select` embeds into a `Statement` via the `.select` constructor.
This is the canonical inclusion of the query sublanguage into the statement
language. -/
def Select.toStatement (q : Select Ref TableRef Fn Agg Collation) :
    Statement Ref TableRef ColName Fn Agg Collation :=
  .select q

end Silmaril.SQLite.SQL
