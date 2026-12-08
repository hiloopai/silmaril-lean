module

import Silmaril.Semantics.SQLite.Relational.Arithmetic.Defs

/-! Proofs for the arithmetic expression mode agreement theorems.

The hypothesis was strengthened from "no overflow errors" to "no errors at all" in
checked mode. This is necessary because SQLite mode returns NULL for division by zero
(not an error) and promotes `minValue / -1` to REAL (not an error), so the modes
disagree on those cases too.

Both `evalBinopChecked` and `evalBinopSqlite` share `evalBinopRealReal` for real-real
and mixed-type promotion cases, so agreement on those branches is definitional.

The main expression agreement theorem (`eval_agree_of_noOverflow`) uses a term-mode
proof (pattern matching) rather than the `induction` tactic, because `Expr` is a
nested inductive type (`List Expr` in the `.call` constructor) which the `induction`
tactic does not support.

**Note on proof strategy:** these functions live inside `@[expose] public section`.
For non-recursive functions (`evalBinopChecked`, `evalBinopSqlite`, etc.), `simp only`
with the auto-generated equation lemmas works, and `rfl` works after `cases` splits.

The recursive functions `Expr.evalChecked`, `Expr.evalSqlite`, and `Expr.noOverflow`
use WF-recursion, so the equation lemma compiler only generates the fixpoint unfolding.
With default (`semireducible`) reducibility, the kernel doesn't unfold the function name
inside recursive-call subterms, breaking `rfl` / `change` for branches with recursive
calls (the `.lit` branch works because its result has no recursive references).
We mark these three functions `local reducible` so the kernel fully unfolds them during
definitional equality checks. This enables `rfl` for per-constructor equation lemmas
and `change` for `noOverflow` decomposition, while keeping the increased reducibility
scoped to this proof file. The `allowUnsafeReducibility` option is required because Lean
rejects `attribute [local reducible]` for functions already indexed in simp/typeclass
data structures; this override is safe — it controls unfolding strategy, not logical
content. -/

namespace Silmaril.SQLite.Relational.Arithmetic.Proofs.Arithmetic

open Silmaril.SQLite.Relational.Arithmetic

-- Make WF-recursive functions fully reducible within this proof file,
-- so the kernel can establish definitional equalities involving recursive calls.
-- The `allowUnsafeReducibility` option permits overriding the reducibility annotation
-- for functions already compiled into simp/typeclass term-indexing data structures.
-- This is sound: it only controls unfolding aggressiveness, not logical content.
-- Note: `set_option ... in` would scope the attribute to that single command and discard
-- the `local reducible` when the temporary scope ends; we need the option to persist so
-- that the subsequent proofs see the increased reducibility.
set_option allowUnsafeReducibility true
attribute [local reducible] Expr.evalChecked Expr.evalSqlite Expr.noOverflow

/-! ## Equation lemmas for recursive functions

These are proved by `rfl` / `Iff.rfl` via the kernel, now that the functions are
`local reducible`. The auto-generated equation lemmas only give the WF-fixpoint
unfolding, which `simp` cannot reduce; these per-constructor versions are what
the structured proofs need. -/

private theorem evalChecked_binop {ops : RealOps} {env : FunEnv}
    {op : BinOp} {lhs rhs : Expr} :
    Expr.evalChecked ops env (.binop op lhs rhs) =
    match lhs.evalChecked ops env, rhs.evalChecked ops env with
    | .value lv, .value rv => evalBinopChecked ops op lv rv
    | .error e, _ => .error e
    | .value _, .error e => .error e := rfl

private theorem evalSqlite_binop {ops : RealOps} {env : FunEnv}
    {op : BinOp} {lhs rhs : Expr} :
    Expr.evalSqlite ops env (.binop op lhs rhs) =
    match lhs.evalSqlite ops env, rhs.evalSqlite ops env with
    | .value lv, .value rv => evalBinopSqlite ops op lv rv
    | .error e, _ => .error e
    | .value _, .error e => .error e := rfl

private theorem evalChecked_neg {ops : RealOps} {env : FunEnv} {operand : Expr} :
    Expr.evalChecked ops env (.neg operand) =
    match operand.evalChecked ops env with
    | .value v => evalNegChecked ops v
    | .error e => .error e := rfl

private theorem evalSqlite_neg {ops : RealOps} {env : FunEnv} {operand : Expr} :
    Expr.evalSqlite ops env (.neg operand) =
    match operand.evalSqlite ops env with
    | .value v => evalNegSqlite ops v
    | .error e => .error e := rfl

private theorem evalChecked_call {ops : RealOps} {env : FunEnv}
    {name : String} {args : List Expr} :
    Expr.evalChecked ops env (.call name args) =
    let results := args.map (Expr.evalChecked ops env)
    match results.find? (fun r => match r with | .error _ => true | _ => false) with
    | some (.error e) => .error e
    | _ =>
      let values := results.filterMap (fun r => match r with | .value v => some v | _ => none)
      match env.lookup name values.length with
      | some impl => impl.eval values
      | none => .error (.unknownFunction name values.length) := rfl

private theorem evalSqlite_call {ops : RealOps} {env : FunEnv}
    {name : String} {args : List Expr} :
    Expr.evalSqlite ops env (.call name args) =
    let results := args.map (Expr.evalSqlite ops env)
    match results.find? (fun r => match r with | .error _ => true | _ => false) with
    | some (.error e) => .error e
    | _ =>
      let values := results.filterMap (fun r => match r with | .value v => some v | _ => none)
      match env.lookup name values.length with
      | some impl => impl.eval values
      | none => .error (.unknownFunction name values.length) := rfl

/-! ## Helpers for integer-integer binary operations -/

private theorem int_int_add_agree (ops : RealOps) (a b : Int64)
    (h : ∀ e, evalBinopChecked ops .add (.integer a) (.integer b) ≠ .error e) :
    evalBinopChecked ops .add (.integer a) (.integer b) =
    evalBinopSqlite ops .add (.integer a) (.integer b) := by
  simp only [evalBinopChecked, evalBinopSqlite]
  cases hc : checkedAdd a b with
  | some r => rfl
  | none =>
    exfalso
    exact h .overflow (by simp only [evalBinopChecked]; simp [hc])

private theorem int_int_sub_agree (ops : RealOps) (a b : Int64)
    (h : ∀ e, evalBinopChecked ops .sub (.integer a) (.integer b) ≠ .error e) :
    evalBinopChecked ops .sub (.integer a) (.integer b) =
    evalBinopSqlite ops .sub (.integer a) (.integer b) := by
  simp only [evalBinopChecked, evalBinopSqlite]
  cases hc : checkedSub a b with
  | some r => rfl
  | none =>
    exfalso
    exact h .overflow (by simp only [evalBinopChecked]; simp [hc])

private theorem int_int_mul_agree (ops : RealOps) (a b : Int64)
    (h : ∀ e, evalBinopChecked ops .mul (.integer a) (.integer b) ≠ .error e) :
    evalBinopChecked ops .mul (.integer a) (.integer b) =
    evalBinopSqlite ops .mul (.integer a) (.integer b) := by
  simp only [evalBinopChecked, evalBinopSqlite]
  cases hc : checkedMul a b with
  | some r => rfl
  | none =>
    exfalso
    exact h .overflow (by simp only [evalBinopChecked]; simp [hc])

private theorem int_int_div_agree (ops : RealOps) (a b : Int64)
    (h : ∀ e, evalBinopChecked ops .div (.integer a) (.integer b) ≠ .error e) :
    evalBinopChecked ops .div (.integer a) (.integer b) =
    evalBinopSqlite ops .div (.integer a) (.integer b) := by
  -- Step 1: b ≠ 0 (otherwise checked mode gives .error .divisionByZero)
  have hb : (b == 0) = false := by
    cases h' : (b == 0) with
    | false => rfl
    | true => exact absurd (by simp [evalBinopChecked, checkedDiv, h']) (h .divisionByZero)
  -- Step 2: fitsInt64 (otherwise checked mode gives .error .overflow)
  have hf : fitsInt64 (a.toInt.tdiv b.toInt) = true := by
    cases h' : fitsInt64 (a.toInt.tdiv b.toInt) with
    | true => rfl
    | false => exact absurd (by simp [evalBinopChecked, checkedDiv, hb, h']) (h .overflow)
  -- Step 3: not minValue/-1 (contradicts fitsInt64)
  cases hm : a == Int64.minValue && b == Int64.ofInt (-1) with
  | false =>
    -- Normal path: both sides agree. simp decomposes the boolean condition into
    -- Props, leaving residual implications a = minValue → b = -1 → ...
    simp [evalBinopChecked, evalBinopSqlite, checkedDiv, hb, hf]
    intro ha hb'
    simp [ha, hb'] at hm
  | true =>
    -- minValue/-1 contradicts fitsInt64
    exfalso
    have ha := (Bool.and_eq_true_iff.mp hm).1
    have hbm := (Bool.and_eq_true_iff.mp hm).2
    rw [beq_iff_eq] at ha hbm
    rw [ha, hbm] at hf
    exact absurd hf (by decide)

private theorem int_int_rem_agree (ops : RealOps) (a b : Int64)
    (h : ∀ e, evalBinopChecked ops .rem (.integer a) (.integer b) ≠ .error e) :
    evalBinopChecked ops .rem (.integer a) (.integer b) =
    evalBinopSqlite ops .rem (.integer a) (.integer b) := by
  -- b ≠ 0 (otherwise checked mode gives .error .divisionByZero)
  have hb : (b == 0) = false := by
    cases h' : (b == 0) with
    | false => rfl
    | true => exact absurd (by simp [evalBinopChecked, checkedRem, h']) (h .divisionByZero)
  -- Both sides simplify to .value (.integer (Int64.ofInt (a.toInt.tmod b.toInt)))
  simp [evalBinopChecked, evalBinopSqlite, checkedRem, hb]

/-! ## Main agreement theorems -/

/-- Binary operation agreement. For real-real and mixed-type cases, both modes
share `evalBinopRealReal`, so agreement is definitional. The integer-integer
case dispatches to per-operation helper proofs. -/
theorem evalBinop_agree_of_no_overflow (ops : RealOps) (op : BinOp)
    (lhs rhs : NumericValue)
    (h : ∀ e, evalBinopChecked ops op lhs rhs ≠ .error e) :
    evalBinopChecked ops op lhs rhs = evalBinopSqlite ops op lhs rhs := by
  match lhs, rhs with
  | .null, _ => rfl
  | .integer _, .null => rfl
  | .real _, .null => rfl
  | .integer a, .integer b =>
    cases op with
    | add => exact int_int_add_agree ops a b h
    | sub => exact int_int_sub_agree ops a b h
    | mul => exact int_int_mul_agree ops a b h
    | div => exact int_int_div_agree ops a b h
    | rem => exact int_int_rem_agree ops a b h
  | .real _, .real _ => rfl
  | .integer _, .real _ => rfl
  | .real _, .integer _ => rfl

theorem evalNeg_agree_of_no_overflow (ops : RealOps) (v : NumericValue)
    (h : ∀ e, evalNegChecked ops v ≠ .error e) :
    evalNegChecked ops v = evalNegSqlite ops v := by
  match v with
  | .null => rfl
  | .integer a =>
    simp only [evalNegChecked, evalNegSqlite]
    cases hc : checkedNeg a with
    | some r => rfl
    | none =>
      exfalso
      exact h .overflow (by simp only [evalNegChecked]; simp [hc])
  | .real _ => rfl

/-- Full expression mode agreement. Uses term-mode pattern matching instead of
the `induction` tactic because `Expr` is a nested inductive type. -/
theorem eval_agree_of_noOverflow (ops : RealOps) (env : FunEnv) :
    (expr : Expr) → expr.noOverflow ops env →
    expr.evalChecked ops env = expr.evalSqlite ops env
  | .lit _, _ => rfl
  | .binop op lhs rhs, h => by
    -- Decompose noOverflow via kernel reduction (works with local reducible)
    change lhs.noOverflow ops env ∧ rhs.noOverflow ops env ∧
      (∀ lv rv, lhs.evalChecked ops env = .value lv →
                rhs.evalChecked ops env = .value rv →
                ∀ e, evalBinopChecked ops op lv rv ≠ .error e) at h
    obtain ⟨h_lhs, h_rhs, h_op⟩ := h
    -- Unfold evalChecked/evalSqlite using equation lemmas
    rw [evalChecked_binop, evalSqlite_binop,
        eval_agree_of_noOverflow ops env lhs h_lhs,
        eval_agree_of_noOverflow ops env rhs h_rhs]
    -- Case-split on the intermediate results
    split
    · -- both values
      next lv rv hlv hrv =>
      apply evalBinop_agree_of_no_overflow
      intro e
      have hlv_checked : lhs.evalChecked ops env = .value lv := by
        rw [eval_agree_of_noOverflow ops env lhs h_lhs]; exact hlv
      have hrv_checked : rhs.evalChecked ops env = .value rv := by
        rw [eval_agree_of_noOverflow ops env rhs h_rhs]; exact hrv
      exact h_op lv rv hlv_checked hrv_checked e
    · rfl
    · rfl
  | .neg operand, h => by
    -- Decompose noOverflow via kernel reduction
    change operand.noOverflow ops env ∧
      (∀ v, operand.evalChecked ops env = .value v →
            ∀ e, evalNegChecked ops v ≠ .error e) at h
    obtain ⟨h_op, h_neg⟩ := h
    -- Unfold evalChecked/evalSqlite using equation lemmas
    rw [evalChecked_neg, evalSqlite_neg,
        eval_agree_of_noOverflow ops env operand h_op]
    split
    · next v hv =>
      apply evalNeg_agree_of_no_overflow
      intro e
      have hv_checked : operand.evalChecked ops env = .value v := by
        rw [eval_agree_of_noOverflow ops env operand h_op]; exact hv
      exact h_neg v hv_checked e
    · rfl
  | .call _name args, h => by
    -- Decompose noOverflow via kernel reduction
    change (∀ arg, arg ∈ args → arg.noOverflow ops env) ∧ True at h
    obtain ⟨h_args, _⟩ := h
    -- Unfold evalChecked/evalSqlite using equation lemmas
    rw [evalChecked_call, evalSqlite_call]
    have hmaps : args.map (Expr.evalChecked ops env) = args.map (Expr.evalSqlite ops env) := by
      apply List.map_congr_left
      intro a ha
      exact eval_agree_of_noOverflow ops env a (h_args a ha)
    simp only [hmaps]

/-! ## Division by zero -/

theorem evalBinop_div_by_zero_checked (ops : RealOps) (a : Int64) :
    evalBinopChecked ops .div (.integer a) (.integer 0) = .error .divisionByZero := by
  simp [evalBinopChecked, checkedDiv]

/-- In SQLite mode, integer division by zero returns NULL (not an error).
Ref: vdbe.c OP_Divide, `goto arithmetic_result_is_null`. -/
theorem evalBinop_div_by_zero_sqlite (ops : RealOps) (a : Int64) :
    evalBinopSqlite ops .div (.integer a) (.integer 0) = .value .null := by
  simp [evalBinopSqlite]

/-! ## Unknown functions -/

/-- Helper: when all expressions evaluate to values, the mapped result list has
no errors and its filtered values have the same length as the input. -/
private theorem map_all_values (ops : RealOps) (env : FunEnv) (args : List Expr)
    (hargs : ∀ arg, arg ∈ args → ∃ v, arg.evalChecked ops env = .value v) :
    (args.map (Expr.evalChecked ops env)).find?
      (fun r => match r with | .error _ => true | _ => false) = none ∧
    ((args.map (Expr.evalChecked ops env)).filterMap
      (fun r => match r with | .value v => some v | _ => none)).length = args.length := by
  induction args with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih_rest =>
    have ha := hargs a (.head rest)
    have hrest := fun arg hmem => hargs arg (.tail a hmem)
    obtain ⟨v, hv⟩ := ha
    obtain ⟨ih1, ih2⟩ := ih_rest hrest
    constructor
    · simp only [List.map_cons, List.find?_cons]
      rw [hv]
      simp only
      exact ih1
    · simp only [List.map_cons, List.filterMap_cons, hv, List.length_cons, ih2]

/-- When all arguments evaluate to values and the function is not in the environment,
the call returns an unknownFunction error. The arity in the error is the number of
arguments that successfully evaluated. -/
theorem eval_unknown_function (ops : RealOps) (env : FunEnv) (name : String) (args : List Expr)
    (h : env.lookup name args.length = none)
    (hargs : ∀ arg, arg ∈ args → ∃ v, arg.evalChecked ops env = .value v) :
    ∃ n, (Expr.call name args).evalChecked ops env = .error (.unknownFunction name n) := by
  rw [evalChecked_call]
  obtain ⟨hno_err, hlen⟩ := map_all_values ops env args hargs
  simp only [hno_err, hlen, h]
  exact ⟨args.length, rfl⟩

end Silmaril.SQLite.Relational.Arithmetic.Proofs.Arithmetic
