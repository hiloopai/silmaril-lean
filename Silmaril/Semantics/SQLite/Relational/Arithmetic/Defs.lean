module

public import Silmaril.Semantics.SQLite.Relational.Value.Defs

/-!
# SQLite arithmetic expression core

A tiny expression language over SQLite values with two evaluation modes:

* **Checked mode** treats signed-64-bit overflow as abstract undefined behaviour (UB).
  Every intermediate must fit in `Int64`; overflow on any path is flagged.
* **SQLite mode** follows SQLite's numeric semantics: overflowing integer `+`, `-`, `*`
  promotes both operands to `REAL` (IEEE 754 binary64) and retries the operation in
  floating point. Division by zero (integer or real) returns NULL. Integer
  `minValue / -1` promotes to REAL. Unary negation of minValue promotes to REAL
  (SQLite compiles `-x` as `OP_Subtract(0, x)`). The `%` operator on real operands
  is not modeled in this core (returns NULL). NULL propagates.

The function environment is parameterized: callers declare available functions by name,
arity and sort, with outcomes. `sin`/`cos` are optional interpreted examples; SQLite math
functions may depend on compile-time options, so no unconditional claims are made.

## Scope

Operators: integer `+`, `-`, `*`, unary negation. Division and remainder are included
with explicit zero-denominator handling. Mixed integer/real binary operations promote the
integer operand to REAL before the operation, following SQLite's type affinity rules.

Coercions: `SqlValue → NumericValue` extracts the numeric content (integer or real),
mapping NULL to NULL and text/blob to NULL (the operand-conversion rule for arithmetic).

## Limitations

* No text or blob arithmetic (concatenation, LIKE, etc.). Text operands yield NULL
  in this model; real SQLite parses text as numeric (e.g., `'abc'` → `0`).
* Binary64 operations are parameterized (`RealOps`), not axiomatized to full IEEE 754.
  A concrete lawful instance can be supplied separately.
* The `%` (remainder) operator on real or mixed operands is not modeled: both modes
  return NULL. Real SQLite casts operands to `i64`, computes `%`, and returns REAL.
* No aggregate or window functions in this core; only scalar functions.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Arithmetic

/-! ## Numeric extraction -/

/-- The numeric content of a SQL value for arithmetic. `null` is the SQL NULL that
propagates through arithmetic. `integer` and `real` carry the operand data. -/
inductive NumericValue where
  | null
  | integer (value : Int64)
  | real (value : Real)
  deriving DecidableEq, Repr

/-- Extract the numeric content of a SQL value. Text and blob yield NULL for arithmetic.
Note: real SQLite parses text as numeric (`'abc'` → `0`, so `SELECT 'abc' + 1` → `1`);
this model maps text/blob to NULL instead, a deliberate scope restriction. We model the
numeric operand-conversion rule, not the full CAST or text-to-numeric affinity system. -/
def NumericValue.ofSql : SqlValue → NumericValue
  | .null => .null
  | .integer i => .integer i
  | .real r => .real r
  | .text _ | .blob _ => .null

/-- Inject a numeric result back into the SQL value domain. -/
def NumericValue.toSql : NumericValue → SqlValue
  | .null => .null
  | .integer i => .integer i
  | .real r => .real r

/-! ## Arithmetic errors -/

/-- Distinguished error outcomes for arithmetic operations. -/
inductive ArithError where
  /-- Signed 64-bit integer overflow in checked mode. -/
  | overflow
  /-- Division or remainder with a zero denominator. -/
  | divisionByZero
  /-- A function name or arity not present in the environment. -/
  | unknownFunction (name : String) (arity : Nat)
  /-- A SQL type error (e.g. applying arithmetic to a blob). -/
  | typeError
  deriving DecidableEq, Repr

/-- The result of evaluating an expression. `null` is the SQL NULL propagation outcome,
distinct from errors. -/
inductive EvalResult where
  | value (v : NumericValue)
  | error (e : ArithError)
  deriving DecidableEq, Repr

namespace EvalResult

def ofNumeric (v : NumericValue) : EvalResult := .value v

def toSql? : EvalResult → Option SqlValue
  | .value v => some v.toSql
  | .error _ => none

end EvalResult

/-! ## Signed 64-bit checked arithmetic -/

/-- The mathematical value of an `Int64`, as an unbounded integer. -/
def int64ToInt (i : Int64) : Int := i.toInt

/-- True when the mathematical result fits in signed 64 bits. -/
def fitsInt64 (n : Int) : Bool :=
  -9223372036854775808 ≤ n && n ≤ 9223372036854775807

/-- Checked addition: `none` on overflow. -/
def checkedAdd (a b : Int64) : Option Int64 :=
  let r := a.toInt + b.toInt
  if fitsInt64 r then some (Int64.ofInt r) else none

/-- Checked subtraction: `none` on overflow. -/
def checkedSub (a b : Int64) : Option Int64 :=
  let r := a.toInt - b.toInt
  if fitsInt64 r then some (Int64.ofInt r) else none

/-- Checked multiplication: `none` on overflow. -/
def checkedMul (a b : Int64) : Option Int64 :=
  let r := a.toInt * b.toInt
  if fitsInt64 r then some (Int64.ofInt r) else none

/-- Checked negation: `none` on overflow (minValue). -/
def checkedNeg (a : Int64) : Option Int64 :=
  let r := -a.toInt
  if fitsInt64 r then some (Int64.ofInt r) else none

/-- Integer division truncated toward zero (C99/SQLite convention); `none` on zero
denominator or `minValue / -1` overflow. Uses `Int.tdiv`, not Lean's Euclidean `/`. -/
def checkedDiv (a b : Int64) : Option Int64 :=
  if b == 0 then none
  else
    let r := a.toInt.tdiv b.toInt
    if fitsInt64 r then some (Int64.ofInt r) else none

/-- Integer remainder truncated toward zero (C99/SQLite convention); `none` on zero
denominator. The result sign follows the dividend. Uses `Int.tmod`, not Lean's
Euclidean `%`. -/
def checkedRem (a b : Int64) : Option Int64 :=
  if b == 0 then none
  else some (Int64.ofInt (a.toInt.tmod b.toInt))

/-! ## Binary64 operations (parameterized) -/

/-- A record of binary64 arithmetic operations. Instantiate with a concrete IEEE 754
model or leave abstract for parametric reasoning. The operations return `Option Real`
(the repo's NaN-free binary64 wrapper); a NaN result maps to `none`. -/
structure RealOps where
  add : Real → Real → Option Real
  sub : Real → Real → Option Real
  mul : Real → Real → Option Real
  div : Real → Real → Option Real
  neg : Real → Option Real
  /-- Convert a signed 64-bit integer to binary64 (round-to-nearest, ties-to-even).
  Returns `none` only if the conversion would produce NaN, which cannot happen for
  finite integers; a lawful instance always returns `some`. -/
  ofInt64 : Int64 → Option Real

/-! ## Binary operators -/

/-- The binary arithmetic operators in the core. -/
inductive BinOp where
  | add | sub | mul | div | rem
  deriving DecidableEq, Repr

/-! ## Function environment -/

/-- A scalar function signature: name, number of arguments, and whether it is
deterministic. -/
structure FunSig where
  name : String
  arity : Nat
  deterministic : Bool := true
  deriving DecidableEq, Repr

/-- A scalar function implementation over numeric values. The function may return
an error or a numeric value. The list length is guaranteed to equal `sig.arity`
at the call site. -/
structure FunImpl where
  sig : FunSig
  eval : List NumericValue → EvalResult

/-- A function environment: a partial map from (name, arity) to implementations.
Parameterize this to describe what functions are available in a given SQLite build. -/
structure FunEnv where
  lookup : String → Nat → Option FunImpl
  /-- Every returned implementation has a matching signature. -/
  lookup_sig : ∀ name arity impl,
    lookup name arity = some impl → impl.sig.name = name ∧ impl.sig.arity = arity

/-- The empty function environment: no functions available. -/
def FunEnv.empty : FunEnv where
  lookup _ _ := none
  lookup_sig _ _ _ h := nomatch h

/-! ## Expression AST -/

/-- A tiny arithmetic expression over SQL values. -/
inductive Expr where
  /-- A literal SQL value. -/
  | lit (value : SqlValue)
  /-- A binary arithmetic operation. -/
  | binop (op : BinOp) (lhs rhs : Expr)
  /-- Unary negation. -/
  | neg (operand : Expr)
  /-- A scalar function call. -/
  | call (name : String) (args : List Expr)

/-- Custom induction principle for `Expr`. The standard `induction` tactic does not
support `Expr` because it is a nested inductive type (`List Expr` in `.call`). This
principle provides membership-based inductive hypotheses for the `.call` case, following
the pattern used by `Ty.induction_on` and `Tree.induction` elsewhere in the library. -/
@[elab_as_elim]
theorem Expr.inductionOn {motive : Expr → Prop}
    (lit : ∀ v, motive (.lit v))
    (binop : ∀ op lhs rhs, motive lhs → motive rhs → motive (.binop op lhs rhs))
    (neg : ∀ operand, motive operand → motive (.neg operand))
    (call : ∀ name args, (∀ arg, arg ∈ args → motive arg) → motive (.call name args)) :
    ∀ e, motive e
  | .lit v => lit v
  | .binop op lhs rhs =>
    binop op lhs rhs (Expr.inductionOn lit binop neg call lhs)
                     (Expr.inductionOn lit binop neg call rhs)
  | .neg operand => neg operand (Expr.inductionOn lit binop neg call operand)
  | .call name args =>
    call name args (fun arg _ => Expr.inductionOn lit binop neg call arg)

/-! ## Evaluation: real-real helper -/

/-- Binary operation on two real operands. This helper is shared by both checked and SQLite
modes for real-real operations and mixed-type promotion cases. The factoring eliminates
recursion in the evaluators (integer promotions call this directly instead of recursing
with promoted operands). -/
def evalBinopRealReal (ops : RealOps) (op : BinOp) (a b : Real) : EvalResult :=
  match op with
  | .add => match ops.add a b with
    | some r => .value (.real r)
    | none => .value .null  -- NaN → NULL
  | .sub => match ops.sub a b with
    | some r => .value (.real r)
    | none => .value .null
  | .mul => match ops.mul a b with
    | some r => .value (.real r)
    | none => .value .null
  | .div => match ops.div a b with
    | some r => .value (.real r)
    | none => .value .null  -- real div by 0.0 → NULL in SQLite
  | .rem => .value .null  -- real % real: not modeled (SQLite casts to int; see Limitations)

/-! ## Evaluation: checked mode -/

/-- Evaluate a binary operation in checked mode. Integer overflow is UB (returns `overflow`).
NULL propagates. Mixed int/real promotes the integer to real. -/
def evalBinopChecked (ops : RealOps) (op : BinOp) (lhs rhs : NumericValue) : EvalResult :=
  match lhs, rhs with
  | .null, _ => .value .null
  | .integer _, .null => .value .null
  | .real _, .null => .value .null
  | .integer a, .integer b =>
    match op with
    | .add => match checkedAdd a b with
      | some r => .value (.integer r)
      | none => .error .overflow
    | .sub => match checkedSub a b with
      | some r => .value (.integer r)
      | none => .error .overflow
    | .mul => match checkedMul a b with
      | some r => .value (.integer r)
      | none => .error .overflow
    | .div => match checkedDiv a b with
      | some r => .value (.integer r)
      | none => if b == 0 then .error .divisionByZero else .error .overflow
    | .rem => match checkedRem a b with
      | some r => .value (.integer r)
      | none => .error .divisionByZero
  | .real a, .real b => evalBinopRealReal ops op a b
  | .integer a, .real b =>
    match ops.ofInt64 a with
    | some ra => evalBinopRealReal ops op ra b
    | none => .value .null  -- promotion failed (cannot happen for lawful ops)
  | .real a, .integer b =>
    match ops.ofInt64 b with
    | some rb => evalBinopRealReal ops op a rb
    | none => .value .null

/-- Evaluate a unary negation in checked mode. -/
def evalNegChecked (ops : RealOps) (v : NumericValue) : EvalResult :=
  match v with
  | .null => .value .null
  | .integer a => match checkedNeg a with
    | some r => .value (.integer r)
    | none => .error .overflow
  | .real a => match ops.neg a with
    | some r => .value (.real r)
    | none => .value .null

/-- Evaluate an expression in checked mode. -/
def Expr.evalChecked (ops : RealOps) (env : FunEnv) : Expr → EvalResult
  | .lit v => .value (NumericValue.ofSql v)
  | .binop op lhs rhs =>
    match lhs.evalChecked ops env, rhs.evalChecked ops env with
    | .value lv, .value rv => evalBinopChecked ops op lv rv
    | .error e, _ => .error e
    | .value _, .error e => .error e
  | .neg operand =>
    match operand.evalChecked ops env with
    | .value v => evalNegChecked ops v
    | .error e => .error e
  | .call name args =>
    let results := args.map (Expr.evalChecked ops env)
    match results.find? (fun r => match r with | .error _ => true | _ => false) with
    | some (.error e) => .error e
    | _ =>
      let values := results.filterMap (fun r => match r with | .value v => some v | _ => none)
      match env.lookup name values.length with
      | some impl => impl.eval values
      | none => .error (.unknownFunction name values.length)

/-! ## Evaluation: SQLite mode -/

/-- Evaluate a binary operation in SQLite mode. On integer overflow of `+`, `-`, `*`,
both operands are promoted to REAL and the operation is retried in floating point.
This is SQLite's documented behavior: "Integer overflow causes the result to spill
over into floating point." -/
def evalBinopSqlite (ops : RealOps) (op : BinOp) (lhs rhs : NumericValue) : EvalResult :=
  match lhs, rhs with
  | .null, _ => .value .null
  | .integer _, .null => .value .null
  | .real _, .null => .value .null
  | .integer a, .integer b =>
    match op with
    | .add => match checkedAdd a b with
      | some r => .value (.integer r)
      | none =>
        -- SQLite promotes to REAL on overflow
        match ops.ofInt64 a, ops.ofInt64 b with
        | some ra, some rb =>
          match ops.add ra rb with
          | some r => .value (.real r)
          | none => .value .null
        | _, _ => .value .null
    | .sub => match checkedSub a b with
      | some r => .value (.integer r)
      | none =>
        match ops.ofInt64 a, ops.ofInt64 b with
        | some ra, some rb =>
          match ops.sub ra rb with
          | some r => .value (.real r)
          | none => .value .null
        | _, _ => .value .null
    | .mul => match checkedMul a b with
      | some r => .value (.integer r)
      | none =>
        match ops.ofInt64 a, ops.ofInt64 b with
        | some ra, some rb =>
          match ops.mul ra rb with
          | some r => .value (.real r)
          | none => .value .null
        | _, _ => .value .null
    | .div =>
      -- SQLite: SELECT 1/0 → NULL.
      -- Ref: vdbe.c OP_Divide, `if( iA==0 ) goto arithmetic_result_is_null`.
      if b == 0 then .value .null
      -- SQLite: minValue / -1 promotes to REAL (`goto fp_math`).
      -- Ref: vdbe.c OP_Divide, `if( iA==-1 && iB==SMALLEST_INT64 ) goto fp_math`.
      -- Verified: SELECT (-9223372036854775808)/(-1) → 9.22e+18 (typeof=real).
      else if a == Int64.minValue && b == Int64.ofInt (-1) then
        match ops.ofInt64 a, ops.ofInt64 b with
        | some ra, some rb =>
          match ops.div ra rb with
          | some r => .value (.real r)
          | none => .value .null
        | _, _ => .value .null
      else
        -- Normal integer division: truncate toward zero (C99 convention).
        .value (.integer (Int64.ofInt (a.toInt.tdiv b.toInt)))
    | .rem =>
      -- SQLite: SELECT 1%0 → NULL. Ref: vdbe.c OP_Remainder.
      -- minValue % -1 = 0 (normal INTEGER path, no promotion needed).
      if b == 0 then .value .null
      else .value (.integer (Int64.ofInt (a.toInt.tmod b.toInt)))
  | .real a, .real b => evalBinopRealReal ops op a b
  | .integer a, .real b =>
    match ops.ofInt64 a with
    | some ra => evalBinopRealReal ops op ra b
    | none => .value .null
  | .real a, .integer b =>
    match ops.ofInt64 b with
    | some rb => evalBinopRealReal ops op a rb
    | none => .value .null

/-- Evaluate a unary negation in SQLite mode. SQLite compiles unary negation as
`OP_Subtract(0, x)`, so minValue negation goes through the overflow-to-REAL promotion
path. Verified: `SELECT -(-9223372036854775808)` → `9.22e+18` (typeof=real).
Ref: EXPLAIN confirms OP_Subtract, not OP_Negate. -/
def evalNegSqlite (ops : RealOps) (v : NumericValue) : EvalResult :=
  match v with
  | .null => .value .null
  | .integer a =>
    match checkedNeg a with
    | some r => .value (.integer r)
    | none =>
      -- minValue negation overflow: promote to REAL (OP_Subtract(0, x) semantics).
      match ops.ofInt64 a with
      | some ra =>
        match ops.neg ra with
        | some r => .value (.real r)
        | none => .value .null
      | none => .value .null
  | .real a => match ops.neg a with
    | some r => .value (.real r)
    | none => .value .null

/-- Evaluate an expression in SQLite mode. -/
def Expr.evalSqlite (ops : RealOps) (env : FunEnv) : Expr → EvalResult
  | .lit v => .value (NumericValue.ofSql v)
  | .binop op lhs rhs =>
    match lhs.evalSqlite ops env, rhs.evalSqlite ops env with
    | .value lv, .value rv => evalBinopSqlite ops op lv rv
    | .error e, _ => .error e
    | .value _, .error e => .error e
  | .neg operand =>
    match operand.evalSqlite ops env with
    | .value v => evalNegSqlite ops v
    | .error e => .error e
  | .call name args =>
    let results := args.map (Expr.evalSqlite ops env)
    match results.find? (fun r => match r with | .error _ => true | _ => false) with
    | some (.error e) => .error e
    | _ =>
      let values := results.filterMap (fun r => match r with | .value v => some v | _ => none)
      match env.lookup name values.length with
      | some impl => impl.eval values
      | none => .error (.unknownFunction name values.length)

/-! ## Non-overflow predicate -/

/-- A structural/evaluation-based predicate asserting that no intermediate arithmetic
operation on any evaluated path produces an error in checked mode. This covers
overflow, division by zero, and other arithmetic errors — all cases where checked
and SQLite modes may disagree. Function-implementation errors are opaque and not
tracked by this predicate.

Defined as an inductive predicate rather than a recursive `Prop`-valued function
so that the kernel can case-split on proofs without encountering the
`Classical.choice` artifacts that the equation compiler generates for
well-founded-recursive `Prop`-valued functions. -/
inductive Expr.noOverflow (ops : RealOps) (env : FunEnv) : Expr → Prop where
  | lit : ∀ (v : SqlValue), noOverflow ops env (.lit v)
  | binop : ∀ (op : BinOp) (lhs rhs : Expr),
      noOverflow ops env lhs →
      noOverflow ops env rhs →
      (∀ lv rv, lhs.evalChecked ops env = .value lv →
                rhs.evalChecked ops env = .value rv →
                ∀ e, evalBinopChecked ops op lv rv ≠ .error e) →
      noOverflow ops env (.binop op lhs rhs)
  | neg : ∀ (operand : Expr),
      noOverflow ops env operand →
      (∀ v, operand.evalChecked ops env = .value v →
            ∀ e, evalNegChecked ops v ≠ .error e) →
      noOverflow ops env (.neg operand)
  | call : ∀ (name : String) (args : List Expr),
      (∀ arg, arg ∈ args → noOverflow ops env arg) →
      noOverflow ops env (.call name args)

end Silmaril.SQLite.Relational.Arithmetic
