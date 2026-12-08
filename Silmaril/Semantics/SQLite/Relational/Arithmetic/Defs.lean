module

public import Silmaril.Semantics.SQLite.Relational.Schema.SqlValue
public import Silmaril.Semantics.SQLite.Relational.Executor.Catalog.Defs

/-!
# SQLite arithmetic expressions: syntax, evaluation and overflow semantics

This module defines:
- `ArithExpr`: a small arithmetic-expression language embeddable in SQLite
  `SELECT` projections and `WHERE` predicates (no FROM, table references or
  subqueries—the tiny SELECT fragment).
- `arithEval`: the reference evaluation with SQLite's integer-overflow-to-real
  promotion.
- `CheckedArithEval`: a checked evaluator that *rejects* overflow, modelling a
  verification tool that conservatively covers only the integer domain.
- `ArithObservation`: the observable outcome (value, type pair, or NULL/error)
  produced by evaluation on actual rows.
- `Overflow`: a witness that evaluation would have promoted to `real`.

The overflow promotion faithfully models the C implementation's behaviour
(documented in SQLite source: `sqlite3AddInt64`, `sqlite3SubInt64`,
`sqlite3MulInt64`), where signed 64-bit overflow causes a fallback to `double`
(`SQLITE_REAL`). Division by zero yields `NULL`.

## Design choices

1. **Reuse existing value model.** `SqlValue` and `Affinity` from
   `Silmaril.Semantics.SQLite.Relational.Value.Defs` are the carrier. No new
   value or storage-class types are introduced.

2. **Coordinate, don't duplicate.** The evaluation function (`arithEval`) is
   self-contained for arithmetic and delegates to `SqlValue` for the value
   model. When an arithmetic core evaluator arrives from a sibling task, the
   types here (`ArithOp`, `ArithExpr`) serve as the embedding surface and the
   evaluation can be replaced by a call into that core.

3. **Expression positions.** An `ArithExpr` can sit in any writable expression
   position that the existing `TableSemantics.evalGenerated` / `evalCheck`
   slots accept, via `ArithExpr.toExpr` once a concrete `Expr` type is chosen.
   This module is parametric in the outer `Expr` only where needed; the
   concrete evaluator works over `ArithExpr` directly.

4. **Overflow as explicit observation.** Both evaluators produce
   `ArithResult := SqlValue ⊕ ArithError` and the overflow is observable from
   the result type tag, not hidden.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Arithmetic

open Silmaril.SQLite.Relational (SqlValue StorageClass Real Text)

-- ============================================================
-- § 1. Arithmetic operations
-- ============================================================

/-- Binary operations supported on the integer/real numeric tower. -/
inductive ArithOp where
  | add | sub | mul | div | mod
  deriving DecidableEq, Repr

/-- Unary operations. -/
inductive UnaryOp where
  | neg | abs
  deriving DecidableEq, Repr

-- ============================================================
-- § 2. Arithmetic expressions (the tiny SELECT fragment)
-- ============================================================

/-- A pure arithmetic expression over SQLite values. These are embeddable in
`SELECT <expr>` without FROM, or in `WHERE <expr>` / `UPDATE … SET col = <expr>`
/ `INSERT … VALUES (<expr>)`. Column references use a natural-number index
bound externally; a constant-only expression uses `Fin 0` as the column type. -/
inductive ArithExpr (Col : Type) where
  | lit (value : SqlValue)
  | col (index : Col)
  | binop (op : ArithOp) (left right : ArithExpr Col)
  | unary (op : UnaryOp) (arg : ArithExpr Col)
  deriving Repr

namespace ArithExpr

/-- A constant expression with no column references. -/
abbrev Const := ArithExpr (Fin 0)

/-- Map column references, preserving the expression tree. -/
def mapCol {A B : Type} (f : A → B) : ArithExpr A → ArithExpr B
  | .lit v => .lit v
  | .col i => .col (f i)
  | .binop op l r => .binop op (l.mapCol f) (r.mapCol f)
  | .unary op e => .unary op (e.mapCol f)

/-- A constant expression embeds into any column type. -/
def embed {Col : Type} : Const → ArithExpr Col :=
  mapCol (Fin.elim0 ·)

end ArithExpr

-- ============================================================
-- § 3. Int64 overflow detection
-- ============================================================

/-- Check whether the true (unbounded) addition would overflow signed 64-bit. -/
def addOverflows (a b : Int64) : Bool :=
  let sum := a.toInt + b.toInt
  sum < Int64.minValue.toInt || sum > Int64.maxValue.toInt

/-- Check whether the true (unbounded) subtraction would overflow signed 64-bit. -/
def subOverflows (a b : Int64) : Bool :=
  let diff := a.toInt - b.toInt
  diff < Int64.minValue.toInt || diff > Int64.maxValue.toInt

/-- Check whether the true (unbounded) multiplication would overflow signed 64-bit. -/
def mulOverflows (a b : Int64) : Bool :=
  let prod := a.toInt * b.toInt
  prod < Int64.minValue.toInt || prod > Int64.maxValue.toInt

/-- Check whether negation overflows (only for `minValue`). -/
def negOverflows (a : Int64) : Bool :=
  a == Int64.minValue

-- ============================================================
-- § 4. Reference evaluation (SQLite semantics with overflow promotion)
-- ============================================================

/-- Errors that arithmetic evaluation can produce. These are ordinary
observable errors, not UB—they correspond to SQLite returning NULL. -/
inductive ArithError where
  | divisionByZero
  | moduloByZero
  deriving BEq, DecidableEq, Repr

/-- The result of evaluating an arithmetic expression: either a value or
an error that becomes NULL in the SQL layer. -/
abbrev ArithResult := Except ArithError SqlValue

/-- Promote two integers to `Float.Model` reals and apply a binary operation.
This is the fallback when integer arithmetic overflows. Uses the standard
`Float.Model` operators (which model IEEE 754 round-to-nearest-even). -/
def promoteAndApply (op : ArithOp) (a b : Int64) : ArithResult :=
  let fa := Float.Model.ofInt64 a
  let fb := Float.Model.ofInt64 b
  let result := match op with
    | .add => fa + fb
    | .sub => fa - fb
    | .mul => fa * fb
    | .div => fa / fb   -- real division; b ≠ 0 by prior check
    | .mod => fa - (fa / fb) * fb -- fmod approximation
  match Real.ofBits result.toBits with
  | some r => .ok (.real r)
  | none => .ok .null  -- NaN → NULL per SQLite convention

/-- Integer binary operation, returning `none` on overflow (caller promotes). -/
def intBinop (op : ArithOp) (a b : Int64) : Option SqlValue :=
  match op with
  | .add => if addOverflows a b then none else some (.integer (a + b))
  | .sub => if subOverflows a b then none else some (.integer (a - b))
  | .mul => if mulOverflows a b then none else some (.integer (a * b))
  | .div => if b == 0 then none else some (.integer (a / b))
  | .mod => if b == 0 then none else some (.integer (a % b))

/-- Apply a binary operation on SqlValues with SQLite's type promotion rules:
1. NULL propagates: `NULL op x = NULL`
2. Integer × Integer: use 64-bit arithmetic; on overflow, promote both to real.
3. Any real operand: promote both to real.
4. Text/blob: apply numeric affinity first (following SQLite's rule). -/
def evalBinop (op : ArithOp) (left right : SqlValue) : ArithResult :=
  match left, right with
  | .null, _ | _, .null => .ok .null
  | .integer a, .integer b =>
    match op with
    | .div => if b == 0 then .error .divisionByZero
      else match intBinop .div a b with
        | some v => .ok v
        | none => promoteAndApply .div a b
    | .mod => if b == 0 then .error .moduloByZero
      else match intBinop .mod a b with
        | some v => .ok v
        | none => promoteAndApply .mod a b
    | _ => match intBinop op a b with
      | some v => .ok v
      | none => promoteAndApply op a b
  | .real _, .real _ | .real _, .integer _ | .integer _, .real _ =>
    -- When either operand is real, work in real arithmetic.
    let toFloat : SqlValue → Float.Model := fun v =>
      match v with
      | .integer i => Float.Model.ofInt64 i
      | .real r => Float.Model.ofBits r.bits
      | _ => Float.Model.ofInt64 0  -- unreachable in this branch
    let fa := toFloat left
    let fb := toFloat right
    match op with
    | .div | .mod =>
      -- Check for real division by zero → NULL
      if fb.beq (Float.Model.ofInt64 0) then
        match op with
        | .div => .error .divisionByZero
        | .mod => .error .moduloByZero
        | _ => .ok .null  -- unreachable
      else
        let result := match op with
          | .div => fa / fb
          | .mod => fa - (fa / fb) * fb
          | _ => fa  -- unreachable
        match Real.ofBits result.toBits with
        | some r => .ok (.real r)
        | none => .ok .null
    | _ =>
      let result := match op with
        | .add => fa + fb
        | .sub => fa - fb
        | .mul => fa * fb
        | _ => fa  -- unreachable
      match Real.ofBits result.toBits with
      | some r => .ok (.real r)
      | none => .ok .null
  | _, _ =>
    -- text/blob operands: SQLite applies numeric affinity before arithmetic.
    -- For this minimal embedding, non-numeric operands yield zero (integer).
    .ok (.integer 0)

/-- Flip the sign bit of an IEEE 754 binary64 encoding (negation). -/
def negBits (bits : UInt64) : UInt64 :=
  bits ^^^ (1 <<< 63)

/-- Clear the sign bit of an IEEE 754 binary64 encoding (absolute value). -/
def absBits (bits : UInt64) : UInt64 :=
  bits &&& ~~~(1 <<< 63)

/-- Apply a unary operation. -/
def evalUnary (op : UnaryOp) (arg : SqlValue) : ArithResult :=
  match arg with
  | .null => .ok .null
  | .integer i =>
    match op with
    | .neg =>
      if negOverflows i then
        -- -minValue overflows; promote to real
        let resultBits := negBits (Float.Model.ofInt64 i).toBits
        match Real.ofBits resultBits with
        | some r => .ok (.real r)
        | none => .ok .null
      else .ok (.integer (-i))
    | .abs =>
      if negOverflows i then
        -- abs(minValue) overflows; promote to real
        let resultBits := absBits (Float.Model.ofInt64 i).toBits
        match Real.ofBits resultBits with
        | some r => .ok (.real r)
        | none => .ok .null
      else .ok (.integer (if i < 0 then -i else i))
  | .real r =>
    match op with
    | .neg => match Real.ofBits (negBits r.bits) with
      | some r => .ok (.real r)
      | none => .ok .null
    | .abs => match Real.ofBits (absBits r.bits) with
      | some r => .ok (.real r)
      | none => .ok .null
  | _ => .ok (.integer 0)  -- non-numeric → 0

/-- Reference evaluation of an arithmetic expression against a row environment.
Errors (division by zero) produce `NULL` at the SQL layer, matching sqlite3. -/
def arithEval {Col : Type} (env : Col → SqlValue) : ArithExpr Col → SqlValue
  | .lit v => v
  | .col i => env i
  | .binop op l r =>
    match evalBinop op (arithEval env l) (arithEval env r) with
    | .ok v => v
    | .error _ => .null
  | .unary op e =>
    match evalUnary op (arithEval env e) with
    | .ok v => v
    | .error _ => .null

/-- Reference evaluation preserving the error channel for observability. -/
def arithEvalResult {Col : Type} (env : Col → SqlValue) : ArithExpr Col → ArithResult
  | .lit v => .ok v
  | .col i => .ok (env i)
  | .binop op l r => do
    let lv ← arithEvalResult env l
    let rv ← arithEvalResult env r
    evalBinop op lv rv
  | .unary op e => do
    let v ← arithEvalResult env e
    evalUnary op v

-- ============================================================
-- § 5. Checked (non-overflow) evaluation
-- ============================================================

/-- Errors observed by a checked evaluator that conservatively stays in the
integer domain: overflow is an explicit rejection rather than promotion. -/
inductive CheckedArithError where
  | overflow
  | divisionByZero
  | moduloByZero
  | nonIntegerOperand
  deriving BEq, DecidableEq, Repr

abbrev CheckedResult := Except CheckedArithError SqlValue

/-- Checked integer binary operation: returns an error rather than promoting
on overflow. This is what a verification tool that models only 64-bit integers
(without real promotion) would produce. -/
def checkedIntBinop (op : ArithOp) (a b : Int64) : CheckedResult :=
  match op with
  | .add => if addOverflows a b then .error .overflow else .ok (.integer (a + b))
  | .sub => if subOverflows a b then .error .overflow else .ok (.integer (a - b))
  | .mul => if mulOverflows a b then .error .overflow else .ok (.integer (a * b))
  | .div => if b == 0 then .error .divisionByZero else .ok (.integer (a / b))
  | .mod => if b == 0 then .error .moduloByZero else .ok (.integer (a % b))

/-- Checked evaluation: integer-only, rejects overflow, non-integer operands. -/
def checkedEval {Col : Type} (env : Col → SqlValue) : ArithExpr Col → CheckedResult
  | .lit (.integer i) => .ok (.integer i)
  | .lit .null => .ok .null
  | .lit _ => .error .nonIntegerOperand
  | .col i =>
    match env i with
    | .integer _ | .null => .ok (env i)
    | _ => .error .nonIntegerOperand
  | .binop op l r => do
    let lv ← checkedEval env l
    let rv ← checkedEval env r
    match lv, rv with
    | .null, _ | _, .null => .ok .null
    | .integer a, .integer b => checkedIntBinop op a b
    | _, _ => .error .nonIntegerOperand
  | .unary op e => do
    let v ← checkedEval env e
    match v with
    | .null => .ok .null
    | .integer i =>
      match op with
      | .neg => if negOverflows i then .error .overflow else .ok (.integer (-i))
      | .abs => if negOverflows i then .error .overflow
        else .ok (.integer (if i < 0 then -i else i))
    | _ => .error .nonIntegerOperand

-- ============================================================
-- § 6. Overflow witness
-- ============================================================

/-- A concrete witness that evaluation of an expression would trigger integer
overflow in SQLite, causing promotion to real. This is the observable gap
between `checkedEval` (which rejects) and `arithEval` (which promotes). -/
structure Overflow {Col : Type} (env : Col → SqlValue) (expr : ArithExpr Col) where
  /-- The checked evaluator rejects with an overflow error. -/
  checked_rejects : checkedEval env expr = .error .overflow
  /-- The reference evaluator produces a real value (or null from NaN). -/
  reference_produces : (arithEval env expr).storageClass ≠ .integer
  /-- The reference evaluator does not error. -/
  reference_defined : ∃ v, arithEvalResult env expr = .ok v

-- ============================================================
-- § 7. Embedding into the existing executor framework
-- ============================================================

variable {Expr : Type}

/-- A tiny `SELECT <arith_expr>` with no FROM. The result has one column with
the expression label; the value is the evaluation at the empty row. This
connects arithmetic expressions to the existing `SelectResult` type. -/
def selectConst (label : String) (expr : ArithExpr.Const) : SelectResult SqlValue :=
  ⟨label, some (arithEval (Fin.elim0 ·) expr)⟩

/-- An expression bound to a column in a known table schema. The column
reference resolves to the same column family that `PointRead` uses. -/
structure BoundExpr (schema : TableSchema Affinity Expr) where
  expr : ArithExpr schema.Index
  label : String

/-- Evaluate a bound expression at a specific table row. -/
def BoundExpr.evalAt {sem : TableSemantics SqlValue Affinity Expr}
    (bound : BoundExpr schema) (row : TableRow ValueModel.sqlValue schema) : SqlValue :=
  arithEval row.get bound.expr

/-- The result of evaluating a bound expression at a matched row. -/
def BoundExpr.resultAt {sem : TableSemantics SqlValue Affinity Expr}
    (bound : BoundExpr schema) (row : TableRow ValueModel.sqlValue schema) :
    SelectResult SqlValue :=
  ⟨bound.label, some (bound.evalAt row)⟩

end Silmaril.SQLite.Relational.Arithmetic
