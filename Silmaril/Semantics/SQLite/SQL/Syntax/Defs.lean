module

public import Silmaril.Semantics.SQLite.SQL.Name.Defs

/-! # SQL expression and query syntax

Shared parameterized SQL syntax used at every scope level. All types are
parameterized by `Ref` (the column-reference type, which varies by scope),
`TableRef` (the table-reference type), and three symbol dimensions: `Fn`
(scalar functions), `Agg` (aggregate functions) and `Collation` (collation
sequences). No constructors are duplicated across scope levels: scope
constraints are structural, determined solely by the choice of `Ref` and
`TableRef`. Symbol types are independently parametric: each constructor that
references a callable or collation indexes the specific dimension it uses.

**Modeled subset:** This covers the core expression language (literals, operators,
comparisons, `CASE`, `CAST`, scalar function calls, aggregate function calls,
`COLLATE`, parameter markers, subqueries) and the core query language (`SELECT`,
`FROM` with joins and subqueries, `WHERE`, `GROUP BY`/`HAVING`, `ORDER BY`,
`LIMIT`/`OFFSET`, compound `UNION`/`INTERSECT`/`EXCEPT`). Window functions,
CTEs (`WITH`), `VALUES` clauses as top-level queries, and `NATURAL`/`USING`
join syntax are not yet modeled.

**Symbol resolution.** The AST records syntactic names for functions and
collations; resolution against the catalog is a semantic pass. Instantiate
`Fn`, `Agg`, `Collation` with `String` for unresolved names, or with
`Callable BuiltinX String` (from `Symbol.Defs`) for a typed built-in/
user-defined separation. The separate institutions/signatures task will
formalize the resolution interface.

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
/-- SQL expression, parameterized by column-reference type `Ref`,
table-reference type `TableRef`, and three symbol dimensions: `Fn` (scalar
function names), `Agg` (aggregate function names) and `Collation` (collation
sequence names). Shared across all scope levels.

Each symbol constructor indexes into the specific dimension it uses:
- `.call` uses `Fn` (scalar functions)
- `.agg` uses `Agg` (aggregate functions)
- `.collate` uses `Collation` (collation sequences)

This ensures that each symbol dimension is independently parametric: you can
vary `Fn` without changing `Agg` or `Collation`, and vice versa. -/
inductive Expr (Ref TableRef Fn Agg Collation : Type) where
  /-- Column reference (qualified or unqualified depending on scope). -/
  | ref (r : Ref)
  /-- Literal value. -/
  | literal (v : Literal)
  /-- Unary operator application. -/
  | unOp (op : UnaryOp) (operand : Expr Ref TableRef Fn Agg Collation)
  /-- Binary operator application. -/
  | binOp (op : BinaryOp) (left right : Expr Ref TableRef Fn Agg Collation)
  /-- `NOT` (separated from `UnaryOp` for clarity). -/
  | not (operand : Expr Ref TableRef Fn Agg Collation)
  /-- `expr IS NULL`. -/
  | isNull (operand : Expr Ref TableRef Fn Agg Collation)
  /-- `expr IS NOT NULL`. -/
  | isNotNull (operand : Expr Ref TableRef Fn Agg Collation)
  /-- `expr BETWEEN lo AND hi`. -/
  | between (operand lo hi : Expr Ref TableRef Fn Agg Collation)
  /-- `expr NOT BETWEEN lo AND hi`. -/
  | notBetween (operand lo hi : Expr Ref TableRef Fn Agg Collation)
  /-- `expr IN (val, ...)`. -/
  | inList (operand : Expr Ref TableRef Fn Agg Collation)
           (values : List (Expr Ref TableRef Fn Agg Collation))
  /-- `expr NOT IN (val, ...)`. -/
  | notInList (operand : Expr Ref TableRef Fn Agg Collation)
              (values : List (Expr Ref TableRef Fn Agg Collation))
  /-- `expr IN (SELECT ...)`. -/
  | inSelect (operand : Expr Ref TableRef Fn Agg Collation)
             (query : Select Ref TableRef Fn Agg Collation)
  /-- `expr NOT IN (SELECT ...)`. -/
  | notInSelect (operand : Expr Ref TableRef Fn Agg Collation)
                (query : Select Ref TableRef Fn Agg Collation)
  /-- `EXISTS (SELECT ...)`. -/
  | exists_ (query : Select Ref TableRef Fn Agg Collation)
  /-- `NOT EXISTS (SELECT ...)`. -/
  | notExists (query : Select Ref TableRef Fn Agg Collation)
  /-- `CASE` expression. -/
  | case_ (scrutinee : Option (Expr Ref TableRef Fn Agg Collation))
          (branches : List (CaseBranch Ref TableRef Fn Agg Collation))
          (else_ : Option (Expr Ref TableRef Fn Agg Collation))
  /-- `CAST(expr AS type)`. -/
  | cast (operand : Expr Ref TableRef Fn Agg Collation) (typeName : String)
  /-- Scalar function call: `fn(args)`. The `Fn` type indexes this constructor
  specifically—it is the scalar-function dimension of the symbol signature. -/
  | call (fn : Fn) (args : List (Expr Ref TableRef Fn Agg Collation))
  /-- Aggregate function call: `fn(mode args)`, e.g. `COUNT(DISTINCT x)`.
  An empty argument list represents the star form (`COUNT(*)`).
  The `Agg` type indexes this constructor specifically—it is the
  aggregate-function dimension of the symbol signature. -/
  | agg (fn : Agg) (args : List (Expr Ref TableRef Fn Agg Collation))
        (mode : Distinctness)
  /-- `expr COLLATE collation`. The `Collation` type indexes this constructor
  specifically—it is the collation dimension of the symbol signature. -/
  | collate (operand : Expr Ref TableRef Fn Agg Collation) (collation : Collation)
  /-- Scalar subquery: `(SELECT ...)`. -/
  | subquery (query : Select Ref TableRef Fn Agg Collation)
  /-- Bound parameter: `?N` (1-indexed). -/
  | param (index : Nat)

/-- A single `WHEN expr THEN expr` branch of a `CASE` expression. -/
inductive CaseBranch (Ref TableRef Fn Agg Collation : Type) where
  | mk (when_ : Expr Ref TableRef Fn Agg Collation)
       (then_ : Expr Ref TableRef Fn Agg Collation)

/-- An item in the `SELECT` result column list. -/
inductive ResultColumn (Ref TableRef Fn Agg Collation : Type) where
  /-- `expr AS alias` or just `expr`. -/
  | expr (value : Expr Ref TableRef Fn Agg Collation) (alias_ : Option String)
  /-- `*` (all columns from all tables). -/
  | allColumns
  /-- `table.*` (all columns from one table). -/
  | tableColumns (table : TableRef)

/-- A source in the `FROM` clause. -/
inductive FromSource (Ref TableRef Fn Agg Collation : Type) where
  /-- Named table, optionally aliased: `table AS alias`. -/
  | table (ref : TableRef) (alias_ : Option String)
  /-- Subquery: `(SELECT ...) AS alias`. -/
  | subquery (query : Select Ref TableRef Fn Agg Collation) (alias_ : String)
  /-- Join: `left JOIN right ON condition`. -/
  | join (kind : JoinKind) (left right : FromSource Ref TableRef Fn Agg Collation)
         (on_ : Option (Expr Ref TableRef Fn Agg Collation))

/-- A single `ORDER BY` term: expression with direction and null ordering. -/
inductive OrderTerm (Ref TableRef Fn Agg Collation : Type) where
  | mk (key : Expr Ref TableRef Fn Agg Collation) (dir : SortDir) (nulls : NullsOrder)

/-- A complete `SELECT` statement (query expression), including compound
queries, `ORDER BY`, and `LIMIT`. -/
inductive Select (Ref TableRef Fn Agg Collation : Type) where
  /-- A single `SELECT` core query. -/
  | query (mode : Distinctness)
          (columns : List (ResultColumn Ref TableRef Fn Agg Collation))
          (from_ : Option (FromSource Ref TableRef Fn Agg Collation))
          (where_ : Option (Expr Ref TableRef Fn Agg Collation))
          (groupBy : List (Expr Ref TableRef Fn Agg Collation))
          (having : Option (Expr Ref TableRef Fn Agg Collation))
  /-- Compound query: `left UNION|INTERSECT|EXCEPT right`. -/
  | compound (op : CompoundOp) (left right : Select Ref TableRef Fn Agg Collation)
  /-- `query ORDER BY terms`. Applied to the outermost query. -/
  | orderBy (query : Select Ref TableRef Fn Agg Collation)
            (terms : List (OrderTerm Ref TableRef Fn Agg Collation))
  /-- `query LIMIT count OFFSET offset`. -/
  | limit (query : Select Ref TableRef Fn Agg Collation)
          (count : Expr Ref TableRef Fn Agg Collation)
          (offset : Option (Expr Ref TableRef Fn Agg Collation))
end

-- ============================================================
-- § 3. Convenience constructors and accessors
-- ============================================================

namespace CaseBranch

variable {Ref TableRef Fn Agg Collation : Type}

def when_ : CaseBranch Ref TableRef Fn Agg Collation → Expr Ref TableRef Fn Agg Collation
  | .mk w _ => w

def then_ : CaseBranch Ref TableRef Fn Agg Collation → Expr Ref TableRef Fn Agg Collation
  | .mk _ t => t

end CaseBranch

namespace OrderTerm

variable {Ref TableRef Fn Agg Collation : Type}

def key : OrderTerm Ref TableRef Fn Agg Collation → Expr Ref TableRef Fn Agg Collation
  | .mk k _ _ => k

def dir : OrderTerm Ref TableRef Fn Agg Collation → SortDir
  | .mk _ d _ => d

def nulls : OrderTerm Ref TableRef Fn Agg Collation → NullsOrder
  | .mk _ _ n => n

end OrderTerm

-- ============================================================
-- § 4. String-specialized type abbreviations
-- ============================================================

/-- Expression with `String` column and table names (database scope),
`String` for all symbol dimensions (unresolved names). -/
abbrev ExprStr := Expr (TableQual String String) String String String String

/-- Expression with bare `String` column names (table scope). -/
abbrev ExprTableStr := Expr String String String String String

/-- Expression with fully qualified `String` names (multi-database scope). -/
abbrev ExprMultiStr :=
  Expr (DbQual String String String) (DbTableRef String String) String String String

/-- Select query with `String` names (database scope). -/
abbrev SelectStr := Select (TableQual String String) String String String String

/-- Select query with bare `String` names (table scope). -/
abbrev SelectTableStr := Select String String String String String

/-- Select query with fully qualified `String` names (multi-database scope). -/
abbrev SelectMultiStr :=
  Select (DbQual String String String) (DbTableRef String String) String String String

end Silmaril.SQLite.SQL
