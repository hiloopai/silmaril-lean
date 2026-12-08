module

public import Silmaril.Semantics.SQLite.SQL.Name.Defs

/-! # SQL expression and query syntax

Shared parameterized SQL syntax used at every scope level. All types are
parameterized by `Ref` (the column-reference type, which varies by scope) and
`TableRef` (the table-reference type). No constructors are duplicated across
scope levels: scope constraints are structural, determined solely by the choice
of `Ref` and `TableRef`.

**Modeled subset:** This covers the core expression language (literals, operators,
comparisons, `CASE`, `CAST`, function calls, parameter markers, subqueries) and
the core query language (`SELECT`, `FROM` with joins and subqueries, `WHERE`,
`GROUP BY`/`HAVING`, `ORDER BY`, `LIMIT`/`OFFSET`, compound `UNION`/`INTERSECT`/
`EXCEPT`). Window functions, CTEs (`WITH`), `VALUES` clauses as top-level queries,
and `NATURAL`/`USING` join syntax are not yet modeled.

See `Silmaril.Semantics.SQLite.SQL.Coverage` for the complete coverage map. -/

@[expose] public section

namespace Silmaril.SQLite.SQL

-- ============================================================
-- § 1. Enumeration types (outside mutual block)
-- ============================================================

/-- Time literal variants. -/
inductive TimeLiteral where
  | currentTime | currentDate | currentTimestamp
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

/-- SQL literal values at the syntactic level. These are source-text literals,
not the five-class `SqlValue` of the relational semantics. -/
inductive Literal where
  /-- `NULL` keyword. -/
  | null
  /-- Integer literal. -/
  | integer (value : Int)
  /-- Real (floating-point) literal. -/
  | real (value : String)
  /-- String literal (single-quoted). -/
  | text (value : String)
  /-- Blob literal (`X'...'`). -/
  | blob (value : ByteArray)
  /-- Boolean literal (`TRUE`/`FALSE`, aliases for `1`/`0`). -/
  | boolean (value : Bool)
  /-- `CURRENT_TIME`, `CURRENT_DATE` or `CURRENT_TIMESTAMP`. -/
  | currentTime (variant : TimeLiteral)
  deriving DecidableEq, BEq, Inhabited

/-- Unary operators. -/
inductive UnaryOp where
  | neg    -- `-`
  | pos    -- `+` (identity)
  | bitNot -- `~`
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

/-- Binary operators. -/
inductive BinaryOp where
  -- Arithmetic
  | add | sub | mul | div | mod
  -- Comparison
  | eq | ne | lt | le | gt | ge
  -- String
  | concat -- `||`
  -- Bitwise
  | bitAnd | bitOr
  | shiftLeft | shiftRight
  -- Logical
  | and | or
  -- Pattern matching
  | like | glob
  -- Set membership shorthand
  | is | isNot
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

/-- Sort direction for `ORDER BY`. -/
inductive SortDir where
  | asc | desc
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

/-- Null ordering for `ORDER BY`. -/
inductive NullsOrder where
  | first | last | unspecified
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

/-- Join kind for `FROM` clause. -/
inductive JoinKind where
  | inner | left | right | full | cross
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

/-- Compound query operator. -/
inductive CompoundOp where
  | union | unionAll | intersect | except_
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

/-- `DISTINCT` / `ALL` modifier for `SELECT`. -/
inductive Distinctness where
  | all | distinct
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

-- ============================================================
-- § 2. Core syntax (mutual block)
-- ============================================================

mutual
/-- SQL expression, parameterized by column-reference type `Ref` and
table-reference type `TableRef`. Shared across all scope levels. -/
inductive Expr (Ref TableRef : Type) where
  /-- Column reference (qualified or unqualified depending on scope). -/
  | ref (r : Ref)
  /-- Literal value. -/
  | literal (v : Literal)
  /-- Unary operator application. -/
  | unOp (op : UnaryOp) (operand : Expr Ref TableRef)
  /-- Binary operator application. -/
  | binOp (op : BinaryOp) (left right : Expr Ref TableRef)
  /-- `NOT` (separated from `UnaryOp` for clarity). -/
  | not (operand : Expr Ref TableRef)
  /-- `expr IS NULL`. -/
  | isNull (operand : Expr Ref TableRef)
  /-- `expr IS NOT NULL`. -/
  | isNotNull (operand : Expr Ref TableRef)
  /-- `expr BETWEEN lo AND hi`. -/
  | between (operand lo hi : Expr Ref TableRef)
  /-- `expr NOT BETWEEN lo AND hi`. -/
  | notBetween (operand lo hi : Expr Ref TableRef)
  /-- `expr IN (val, ...)`. -/
  | inList (operand : Expr Ref TableRef) (values : List (Expr Ref TableRef))
  /-- `expr NOT IN (val, ...)`. -/
  | notInList (operand : Expr Ref TableRef) (values : List (Expr Ref TableRef))
  /-- `expr IN (SELECT ...)`. -/
  | inSelect (operand : Expr Ref TableRef) (query : Select Ref TableRef)
  /-- `expr NOT IN (SELECT ...)`. -/
  | notInSelect (operand : Expr Ref TableRef) (query : Select Ref TableRef)
  /-- `EXISTS (SELECT ...)`. -/
  | exists_ (query : Select Ref TableRef)
  /-- `NOT EXISTS (SELECT ...)`. -/
  | notExists (query : Select Ref TableRef)
  /-- `CASE` expression. -/
  | case_ (scrutinee : Option (Expr Ref TableRef))
          (branches : List (CaseBranch Ref TableRef))
          (else_ : Option (Expr Ref TableRef))
  /-- `CAST(expr AS type)`. -/
  | cast (operand : Expr Ref TableRef) (typeName : String)
  /-- Function call: `name(args)` or `name(DISTINCT args)`. -/
  | call (name : String) (args : List (Expr Ref TableRef)) (distinct : Bool)
  /-- `expr COLLATE name`. -/
  | collate (operand : Expr Ref TableRef) (name : String)
  /-- Scalar subquery: `(SELECT ...)`. -/
  | subquery (query : Select Ref TableRef)
  /-- Bound parameter: `?N` (1-indexed). -/
  | param (index : Nat)

/-- A single `WHEN expr THEN expr` branch of a `CASE` expression. -/
inductive CaseBranch (Ref TableRef : Type) where
  | mk (when_ : Expr Ref TableRef) (then_ : Expr Ref TableRef)

/-- An item in the `SELECT` result column list. -/
inductive ResultColumn (Ref TableRef : Type) where
  /-- `expr AS alias` or just `expr`. -/
  | expr (value : Expr Ref TableRef) (alias_ : Option String)
  /-- `*` (all columns from all tables). -/
  | allColumns
  /-- `table.*` (all columns from one table). -/
  | tableColumns (table : TableRef)

/-- A source in the `FROM` clause. -/
inductive FromSource (Ref TableRef : Type) where
  /-- Named table, optionally aliased: `table AS alias`. -/
  | table (ref : TableRef) (alias_ : Option String)
  /-- Subquery: `(SELECT ...) AS alias`. -/
  | subquery (query : Select Ref TableRef) (alias_ : String)
  /-- Join: `left JOIN right ON condition`. -/
  | join (kind : JoinKind) (left right : FromSource Ref TableRef)
         (on_ : Option (Expr Ref TableRef))

/-- A single `ORDER BY` term: expression with direction and null ordering. -/
inductive OrderTerm (Ref TableRef : Type) where
  | mk (key : Expr Ref TableRef) (dir : SortDir) (nulls : NullsOrder)

/-- A complete `SELECT` statement (query expression), including compound
queries, `ORDER BY`, and `LIMIT`. -/
inductive Select (Ref TableRef : Type) where
  /-- A single `SELECT` core query. -/
  | query (mode : Distinctness)
          (columns : List (ResultColumn Ref TableRef))
          (from_ : Option (FromSource Ref TableRef))
          (where_ : Option (Expr Ref TableRef))
          (groupBy : List (Expr Ref TableRef))
          (having : Option (Expr Ref TableRef))
  /-- Compound query: `left UNION|INTERSECT|EXCEPT right`. -/
  | compound (op : CompoundOp) (left right : Select Ref TableRef)
  /-- `query ORDER BY terms`. Applied to the outermost query. -/
  | orderBy (query : Select Ref TableRef) (terms : List (OrderTerm Ref TableRef))
  /-- `query LIMIT count OFFSET offset`. -/
  | limit (query : Select Ref TableRef)
          (count : Expr Ref TableRef)
          (offset : Option (Expr Ref TableRef))
end

-- ============================================================
-- § 3. Convenience constructors and accessors
-- ============================================================

namespace CaseBranch

variable {Ref TableRef : Type}

def when_ : CaseBranch Ref TableRef → Expr Ref TableRef
  | .mk w _ => w

def then_ : CaseBranch Ref TableRef → Expr Ref TableRef
  | .mk _ t => t

end CaseBranch

namespace OrderTerm

variable {Ref TableRef : Type}

def key : OrderTerm Ref TableRef → Expr Ref TableRef
  | .mk k _ _ => k

def dir : OrderTerm Ref TableRef → SortDir
  | .mk _ d _ => d

def nulls : OrderTerm Ref TableRef → NullsOrder
  | .mk _ _ n => n

end OrderTerm

-- ============================================================
-- § 4. String-specialized type abbreviations
-- ============================================================

/-- Expression with `String` column and table names (database scope). -/
abbrev ExprStr := Expr (TableQual String String) String

/-- Expression with bare `String` column names (table scope). -/
abbrev ExprTableStr := Expr String String

/-- Expression with fully qualified `String` names (multi-database scope). -/
abbrev ExprMultiStr := Expr (DbQual String String String) (DbTableRef String String)

/-- Select query with `String` names (database scope). -/
abbrev SelectStr := Select (TableQual String String) String

/-- Select query with bare `String` names (table scope). -/
abbrev SelectTableStr := Select String String

/-- Select query with fully qualified `String` names (multi-database scope). -/
abbrev SelectMultiStr := Select (DbQual String String String) (DbTableRef String String)

end Silmaril.SQLite.SQL
