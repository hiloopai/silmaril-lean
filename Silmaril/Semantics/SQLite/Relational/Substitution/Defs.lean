module

public import Silmaril.Semantics.SQLite.Relational.Executor.Catalog.Defs

/-!
# Semantic substitution for a tiny SQLite expression + SELECT-WHERE fragment

This module defines parameter-variable renaming, typed value substitution
(simultaneous by parameter identity), parameter-free specialization/injection,
and closing with bindings for a small SQLite fragment.

## Design decisions

1. **Abstract parameter names.** Parameters are drawn from an abstract type `P`
   with decidable equality. This lets the law land as a reusable statement even
   if canonical AST adapters (`Fin n` contexts, metadata, unbound policy) are
   follow-ups coordinated with the parameter-resolution task.

2. **Disjoint binding domains.** SQL column variables (`ColumnRef`) and
   parameter placeholders (`Param`) occupy disjoint constructors. Substitution
   acts only on `Param`; it never touches column references, identifiers,
   function names, collation names, or table names. This is an explicit
   invariant, not an accident.

3. **Closed value literals ≠ SQL tokens.** A `ClosedExpr` embeds `SqlValue`
   directly as a semantic literal, not as a rendered SQL token. Quoting,
   coercion, and affinity are display/rendering concerns and do not appear in
   the AST-level substitution. The `LitValue` constructor models a typed value
   that the evaluator can observe without parsing SQL text.

4. **Binding, not symbolic substitution.** This module models ordinary SQLite
   parameter binding: each `param` is replaced by a scalar `SqlValue` literal
   via a Lit-map (`close`). It is *not* an expression substitution API for
   replacing parameters by column-dependent or compound expressions. The
   `rename` operation renames parameter identities and does not introduce
   column references or subexpressions. Keep binding (parameter → scalar
   literal) distinct from symbolic substitution (parameter → expression).

5. **Frame assumptions.** The statement/evaluator law
   `eval(close env stmt, db) = evalParameterized stmt env db`
   holds under the frame assumption that `db` is not modified between the
   binding and the evaluation (snapshot isolation within a single step).
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Substitution

open Silmaril.SQLite.Relational (SqlValue StorageClass Affinity)

-- ============================================================
-- § 1. Parameterized expression AST
-- ============================================================

/-- A SQL column reference: a column name resolved against the FROM clause.
   This is disjoint from parameters—substitution never acts on column refs. -/
structure ColumnRef where
  tableName : Option String := none
  columnName : String
  deriving DecidableEq, Repr

/-- A binary comparison operator in the WHERE clause. -/
inductive CompOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- A binary logical operator. -/
inductive LogicOp where
  | and | or
  deriving DecidableEq, Repr

/-- An arithmetic operator. -/
inductive ArithOp where
  | add | sub | mul | div | mod
  deriving DecidableEq, Repr

/-- A parameterized SQL expression over abstract parameter names `P`.

   The key design constraint: `ColumnRef` and `Param` are distinct
   constructors. Substitution acts on `Param`, never on `ColumnRef`,
   identifiers, function names, collation names, or table names.

   `LitValue` embeds a typed `SqlValue` directly—this is a semantic
   literal, not a rendered SQL token. Quoting, affinity/coercion rules
   that apply when *rendering* SQL text are not modeled here. -/
inductive Expr (P : Type) where
  | litValue (value : SqlValue)
  | column (ref : ColumnRef)
  | param (name : P)
  | isNull (expr : Expr P)
  | not (expr : Expr P)
  | comp (op : CompOp) (lhs rhs : Expr P)
  | logic (op : LogicOp) (lhs rhs : Expr P)
  | arith (op : ArithOp) (lhs rhs : Expr P)
  deriving DecidableEq

/-- A parameter-free (closed) expression: no `param` constructors remain. -/
abbrev ClosedExpr := Expr Empty

/-- A simple WHERE clause: a single expression that evaluates to a truth value. -/
structure WhereClause (P : Type) where
  predicate : Expr P
  deriving DecidableEq

/-- A tiny SELECT-WHERE fragment:
   `SELECT columns FROM tableName WHERE predicate`
   with named parameters in the expressions. -/
structure SelectWhere (P : Type) where
  tableName : String
  columns : List String
  «where» : Option (WhereClause P) := none
  deriving DecidableEq

/-- A parameter-free (closed) SELECT-WHERE. -/
abbrev ClosedSelectWhere := SelectWhere Empty

-- ============================================================
-- § 2. Parameter environments (bindings)
-- ============================================================

/-- A total binding environment: every parameter name maps to a SqlValue.
   For partial environments, see `PartialEnv`. -/
abbrev Env (P : Type) := P → SqlValue

/-- A partial environment: some parameters may not yet be bound. -/
abbrev PartialEnv (P : Type) := P → Option SqlValue

/-- A total environment seen as partial: every parameter is bound. -/
def Env.toPartial {P : Type} (env : Env P) : PartialEnv P :=
  fun p => some (env p)

/-- Check whether a partial environment binds every parameter that appears
   in an expression. -/
def Expr.allBound {P : Type} [DecidableEq P] (env : PartialEnv P) : Expr P → Bool
  | .litValue _ | .column _ => true
  | .param name => (env name).isSome
  | .isNull e | .not e => e.allBound env
  | .comp _ l r | .logic _ l r | .arith _ l r => l.allBound env && r.allBound env

-- ============================================================
-- § 3. Parameter renaming
-- ============================================================

/-- Rename parameters in an expression by a function `f : P → Q`.
   This is functorial: `rename id = id` and `rename (g ∘ f) = rename g ∘ rename f`. -/
def Expr.rename {P Q : Type} (f : P → Q) : Expr P → Expr Q
  | .litValue v => .litValue v
  | .column ref => .column ref
  | .param name => .param (f name)
  | .isNull e => .isNull (e.rename f)
  | .not e => .not (e.rename f)
  | .comp op l r => .comp op (l.rename f) (r.rename f)
  | .logic op l r => .logic op (l.rename f) (r.rename f)
  | .arith op l r => .arith op (l.rename f) (r.rename f)

def WhereClause.rename {P Q : Type} (f : P → Q) (w : WhereClause P) : WhereClause Q :=
  ⟨w.predicate.rename f⟩

def SelectWhere.rename {P Q : Type} (f : P → Q) (s : SelectWhere P) : SelectWhere Q :=
  { s with «where» := s.where.map (·.rename f) }

-- ============================================================
-- § 4. Typed value substitution (simultaneous by parameter identity)
-- ============================================================

/-- Bind all parameters simultaneously using a total environment (Lit-map).
   Each `param name` is replaced by `.litValue (env name)` — a scalar literal,
   not a column-dependent or compound expression. The result is a closed
   expression (no parameters remain). This is ordinary SQLite parameter
   binding, not symbolic/expression substitution. -/
def Expr.close {P : Type} (env : Env P) : Expr P → ClosedExpr
  | .litValue v => .litValue v
  | .column ref => .column ref
  | .param name => .litValue (env name)
  | .isNull e => .isNull (e.close env)
  | .not e => .not (e.close env)
  | .comp op l r => .comp op (l.close env) (r.close env)
  | .logic op l r => .logic op (l.close env) (r.close env)
  | .arith op l r => .arith op (l.close env) (r.close env)

def WhereClause.close {P : Type} (env : Env P) (w : WhereClause P) : WhereClause Empty :=
  ⟨w.predicate.close env⟩

def SelectWhere.close {P : Type} (env : Env P) (s : SelectWhere P) : ClosedSelectWhere :=
  { s with «where» := s.where.map (·.close env) }

/-- Partial substitution: replace bound parameters, keep unbound ones.
   Only substitutes parameters that the environment maps. -/
def Expr.substPartial {P : Type} [DecidableEq P] (env : PartialEnv P) : Expr P → Expr P
  | .litValue v => .litValue v
  | .column ref => .column ref
  | .param name => match env name with
    | some v => .litValue v
    | none => .param name
  | .isNull e => .isNull (e.substPartial env)
  | .not e => .not (e.substPartial env)
  | .comp op l r => .comp op (l.substPartial env) (r.substPartial env)
  | .logic op l r => .logic op (l.substPartial env) (r.substPartial env)
  | .arith op l r => .arith op (l.substPartial env) (r.substPartial env)

-- ============================================================
-- § 5. Parameter-free specialization and injection
-- ============================================================

/-- Inject a closed expression into any parameterized context.
   Since `Empty` has no inhabitants, `param` is unreachable. -/
def Expr.inject {P : Type} : ClosedExpr → Expr P
  | .litValue v => .litValue v
  | .column ref => .column ref
  | .param e => e.elim
  | .isNull e => .isNull e.inject
  | .not e => .not e.inject
  | .comp op l r => .comp op l.inject r.inject
  | .logic op l r => .logic op l.inject r.inject
  | .arith op l r => .arith op l.inject r.inject

def WhereClause.inject {P : Type} : WhereClause Empty → WhereClause P :=
  fun w => ⟨w.predicate.inject⟩

def SelectWhere.inject {P : Type} : ClosedSelectWhere → SelectWhere P :=
  fun s => { s with «where» := s.where.map WhereClause.inject }

-- ============================================================
-- § 6. Collecting parameters
-- ============================================================

/-- Collect all parameter names occurring in an expression (with duplicates). -/
def Expr.params {P : Type} : Expr P → List P
  | .litValue _ | .column _ => []
  | .param name => [name]
  | .isNull e | .not e => e.params
  | .comp _ l r | .logic _ l r | .arith _ l r => l.params ++ r.params

/-- An expression is closed (parameter-free) iff its parameter list is empty. -/
def Expr.isClosed {P : Type} (e : Expr P) : Bool := e.params.isEmpty

/-- Count occurrences of a specific parameter. -/
def Expr.paramCount {P : Type} [DecidableEq P] (name : P) : Expr P → Nat
  | .litValue _ | .column _ => 0
  | .param p => if p == name then 1 else 0
  | .isNull e | .not e => e.paramCount name
  | .comp _ l r | .logic _ l r | .arith _ l r => l.paramCount name + r.paramCount name

-- ============================================================
-- § 7. Expression evaluation
-- ============================================================

/-- A row environment providing column values during WHERE evaluation.
   This is a function from column references to optional SqlValues, reflecting
   that column resolution can fail (missing column). -/
abbrev RowEnv := ColumnRef → Option SqlValue

/-- SQLite three-valued logic result. Constructor names avoid collision with `Bool`. -/
inductive SqlBool where
  | isTrue | isFalse | isNull
  deriving DecidableEq, Repr

def SqlBool.and : SqlBool → SqlBool → SqlBool
  | .isFalse, _ | _, .isFalse => .isFalse
  | .isNull, _ | _, .isNull => .isNull
  | .isTrue, .isTrue => .isTrue

def SqlBool.or : SqlBool → SqlBool → SqlBool
  | .isTrue, _ | _, .isTrue => .isTrue
  | .isNull, _ | _, .isNull => .isNull
  | .isFalse, .isFalse => .isFalse

def SqlBool.not : SqlBool → SqlBool
  | .isTrue => .isFalse
  | .isFalse => .isTrue
  | .isNull => .isNull

/-- Convert a three-valued logic result to its SQL integer encoding. -/
def SqlBool.toSqlValue : SqlBool → SqlValue
  | .isTrue => .integer 1
  | .isFalse => .integer 0
  | .isNull => .null

/-- Coerce a SqlValue to SqlBool: NULL → null, 0 → false, else → true.
   This follows SQLite's boolean interpretation. -/
def valueToBool : SqlValue → SqlBool
  | .null => .isNull
  | .integer 0 => .isFalse
  | .integer _ => .isTrue
  | .real r => if r.bits == 0 || r.bits == 0x8000000000000000 then .isFalse else .isTrue
  | .text _ | .blob _ => .isFalse

/-- Expression evaluation errors for the checked/abstract evaluator.

   These are *not* SQLite runtime errors — SQLite itself silently coerces
   types and returns NULL on division by zero. This evaluator is stricter:
   it rejects cross-type arithmetic and missing columns explicitly, so the
   binding law holds for a checked fragment, not all of SQLite's implicit
   coercion surface. -/
inductive EvalError where
  | missingColumn (ref : ColumnRef)
  | typeMismatch (op : String) (lhs rhs : StorageClass)
  deriving DecidableEq, Repr

/-- SQLite comparison uses storage class ordering with NULL propagation.
   This is a simplified model for the tiny fragment. -/
def boolToSqlBool : Bool → SqlBool
  | true => .isTrue
  | false => .isFalse

/-- SQLite comparison uses storage class ordering with NULL propagation.
   This is a simplified model for the tiny fragment. -/
def sqlCompare (op : CompOp) (lhs rhs : SqlValue) : SqlBool :=
  match lhs, rhs with
  | .null, _ | _, .null => .isNull
  | .integer a, .integer b => boolToSqlBool (intCmp op a b)
  | _, _ => .isNull  -- simplified: cross-type comparison returns NULL
where
  intCmp (op : CompOp) (a b : Int64) : Bool :=
    match op with
    | .eq => a == b | .ne => a != b | .lt => a < b
    | .le => a <= b | .gt => a > b | .ge => a >= b

/-- Integer arithmetic with NULL propagation. Division by zero returns NULL
   (SQLite semantics). Cross-type arithmetic returns an error in this
   checked/abstract evaluator (SQLite itself would coerce implicitly). -/
def sqlArith (op : ArithOp) (lhs rhs : SqlValue) : Except EvalError SqlValue :=
  match lhs, rhs with
  | .null, _ | _, .null => .ok .null
  | .integer a, .integer b =>
    match op with
    | .add => .ok (.integer (a + b))
    | .sub => .ok (.integer (a - b))
    | .mul => .ok (.integer (a * b))
    | .div => if b == 0 then .ok .null else .ok (.integer (a / b))
    | .mod => if b == 0 then .ok .null else .ok (.integer (a % b))
  | _, _ => .error (.typeMismatch (repr op).pretty lhs.storageClass rhs.storageClass)

/-- Evaluate an expression given a parameter lookup and a row environment.
   This is the common evaluator: both closed evaluation and parameterized
   evaluation are instances.

   This is a checked/abstract evaluator, not raw SQLite: it rejects
   cross-type arithmetic and missing columns as `EvalError` rather than
   silently coercing. Division by zero returns NULL per SQLite semantics.

   The parameter lookup `resolve : P → SqlValue` replaces `param name` with
   `resolve name`. For closed expressions this is `Empty.elim`; for
   parameterized expressions it is the binding environment. -/
def Expr.evalWith {P : Type} (resolve : P → SqlValue) (row : RowEnv) :
    Expr P → Except EvalError SqlValue
  | .litValue v => .ok v
  | .column ref => match row ref with
    | some v => .ok v
    | none => .error (.missingColumn ref)
  | .param name => .ok (resolve name)
  | .isNull e => match e.evalWith resolve row with
    | .ok v => .ok (.integer (if v == .null then 1 else 0))
    | .error err => .error err
  | .not e => match e.evalWith resolve row with
    | .ok v => .ok (valueToBool v).not.toSqlValue
    | .error err => .error err
  | .comp op l r => match l.evalWith resolve row with
    | .error err => .error err
    | .ok lv => match r.evalWith resolve row with
      | .error err => .error err
      | .ok rv => .ok (sqlCompare op lv rv).toSqlValue
  | .logic op l r => match l.evalWith resolve row with
    | .error err => .error err
    | .ok lv => match r.evalWith resolve row with
      | .error err => .error err
      | .ok rv =>
        let lb := valueToBool lv
        let rb := valueToBool rv
        .ok (match op with
          | .and => (lb.and rb).toSqlValue
          | .or => (lb.or rb).toSqlValue)
  | .arith op l r => match l.evalWith resolve row with
    | .error err => .error err
    | .ok lv => match r.evalWith resolve row with
      | .error err => .error err
      | .ok rv => sqlArith op lv rv

/-- Evaluate a closed expression against a row environment. -/
abbrev ClosedExpr.eval (row : RowEnv) (e : ClosedExpr) : Except EvalError SqlValue :=
  e.evalWith Empty.elim row

/-- Evaluate a parameterized expression given both a row and a parameter
   environment. Semantically equivalent to closing then evaluating, but
   stated directly for the law. -/
abbrev Expr.evalParameterized {P : Type} (env : Env P) (row : RowEnv)
    (e : Expr P) : Except EvalError SqlValue :=
  e.evalWith env row

-- ============================================================
-- § 8. Statement-level evaluation
-- ============================================================

/-- A database snapshot providing table rows for SELECT evaluation. This is
   the read-only view used at the statement evaluation boundary. -/
structure DbSnapshot where
  /-- Look up rows of a table by name. Each row is a function from column
     names to optional values. -/
  tableRows : String → Option (List RowEnv)

/-- Result of evaluating a closed SELECT-WHERE against a database. -/
inductive SelectResult where
  | ok (rows : List (List (String × Option SqlValue)))
  | tableNotFound (name : String)
  | evalError (error : EvalError)

/-- Evaluate a closed SELECT-WHERE against a database snapshot. -/
def ClosedSelectWhere.eval (db : DbSnapshot) (stmt : ClosedSelectWhere) : SelectResult :=
  match db.tableRows stmt.tableName with
  | none => .tableNotFound stmt.tableName
  | some rows =>
    match stmt.where with
    | none => .ok (rows.map (projectRow stmt.columns))
    | some wc =>
      match filterRows wc.predicate rows with
      | .error e => .evalError e
      | .ok filtered => .ok (filtered.map (projectRow stmt.columns))
where
  projectRow (cols : List String) (row : RowEnv) : List (String × Option SqlValue) :=
    cols.map fun c => (c, row ⟨none, c⟩)
  filterRows (pred : ClosedExpr) (rows : List RowEnv) : Except EvalError (List RowEnv) :=
    rows.foldlM (fun acc row => do
      let v ← pred.eval row
      if valueToBool v == .isTrue then return acc ++ [row] else return acc) []

/-- Evaluate a parameterized SELECT-WHERE given a parameter environment. -/
def SelectWhere.evalParameterized {P : Type} (env : Env P) (db : DbSnapshot)
    (stmt : SelectWhere P) : SelectResult :=
  (stmt.close env).eval db

end Silmaril.SQLite.Relational.Substitution
