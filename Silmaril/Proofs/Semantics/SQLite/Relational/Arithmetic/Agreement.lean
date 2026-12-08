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
tactic does not support. -/

namespace Silmaril.SQLite.Relational.Arithmetic.Proofs.Arithmetic

open Silmaril.SQLite.Relational.Arithmetic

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
    have : evalBinopChecked ops .add (.integer a) (.integer b) = .error .overflow := by
      simp only [evalBinopChecked, hc]
    exact h .overflow this

private theorem int_int_sub_agree (ops : RealOps) (a b : Int64)
    (h : ∀ e, evalBinopChecked ops .sub (.integer a) (.integer b) ≠ .error e) :
    evalBinopChecked ops .sub (.integer a) (.integer b) =
    evalBinopSqlite ops .sub (.integer a) (.integer b) := by
  simp only [evalBinopChecked, evalBinopSqlite]
  cases hc : checkedSub a b with
  | some r => rfl
  | none =>
    exfalso
    have : evalBinopChecked ops .sub (.integer a) (.integer b) = .error .overflow := by
      simp only [evalBinopChecked, hc]
    exact h .overflow this

private theorem int_int_mul_agree (ops : RealOps) (a b : Int64)
    (h : ∀ e, evalBinopChecked ops .mul (.integer a) (.integer b) ≠ .error e) :
    evalBinopChecked ops .mul (.integer a) (.integer b) =
    evalBinopSqlite ops .mul (.integer a) (.integer b) := by
  simp only [evalBinopChecked, evalBinopSqlite]
  cases hc : checkedMul a b with
  | some r => rfl
  | none =>
    exfalso
    have : evalBinopChecked ops .mul (.integer a) (.integer b) = .error .overflow := by
      simp only [evalBinopChecked, hc]
    exact h .overflow this

private theorem int_int_div_agree (ops : RealOps) (a b : Int64)
    (h : ∀ e, evalBinopChecked ops .div (.integer a) (.integer b) ≠ .error e) :
    evalBinopChecked ops .div (.integer a) (.integer b) =
    evalBinopSqlite ops .div (.integer a) (.integer b) := by
  simp only [evalBinopChecked, evalBinopSqlite, checkedDiv]
  split
  · -- b == 0: checked returns .error .divisionByZero, contradicts h
    next hb =>
    exfalso
    have : evalBinopChecked ops .div (.integer a) (.integer b) = .error .divisionByZero := by
      simp only [evalBinopChecked, checkedDiv, hb]
    exact h .divisionByZero this
  · -- b ≠ 0
    next hb =>
    split
    · -- fitsInt64: checked returns .value
      next hf =>
      -- Need to show the minValue/-1 special case doesn't apply.
      -- When fitsInt64 (a.toInt.tdiv b.toInt), the quotient fits in Int64.
      -- But minValue / -1 = 2^63 which does NOT fit, so fitsInt64 is false
      -- for that case — contradiction with hf.
      cases hm : a == Int64.minValue && b == Int64.ofInt (-1)
      · -- not minValue/-1: normal division path, both modes agree
        rfl
      · -- minValue/-1: contradicts fitsInt64
        exfalso
        have ha := (Bool.and_eq_true_iff.mp hm).1
        have hb' := (Bool.and_eq_true_iff.mp hm).2
        rw [beq_iff_eq] at ha hb'
        rw [ha, hb'] at hf
        exact absurd hf (by decide)
    · -- doesn't fit → overflow, contradicts h
      next hf =>
      exfalso
      have : evalBinopChecked ops .div (.integer a) (.integer b) = .error .overflow := by
        simp only [evalBinopChecked, checkedDiv, hb, hf]
      exact h .overflow this

private theorem int_int_rem_agree (ops : RealOps) (a b : Int64)
    (h : ∀ e, evalBinopChecked ops .rem (.integer a) (.integer b) ≠ .error e) :
    evalBinopChecked ops .rem (.integer a) (.integer b) =
    evalBinopSqlite ops .rem (.integer a) (.integer b) := by
  simp only [evalBinopChecked, evalBinopSqlite, checkedRem]
  split
  · -- b == 0: checked returns .error .divisionByZero, contradicts h
    next hb =>
    exfalso
    have : evalBinopChecked ops .rem (.integer a) (.integer b) = .error .divisionByZero := by
      simp only [evalBinopChecked, checkedRem, hb]
    exact h .divisionByZero this
  · -- b ≠ 0: both modes return the same integer
    next hb =>
    rfl

/-! ## Main agreement theorems -/

/-- Binary operation agreement. For real-real and mixed-type cases, both modes
share `evalBinopRealReal`, so agreement is definitional. The integer-integer
case dispatches to per-operation helper proofs. -/
theorem evalBinop_agree_of_no_overflow (ops : RealOps) (op : BinOp)
    (lhs rhs : NumericValue)
    (h : ∀ e, evalBinopChecked ops op lhs rhs ≠ .error e) :
    evalBinopChecked ops op lhs rhs = evalBinopSqlite ops op lhs rhs := by
  match lhs, rhs with
  | .null, _ =>
    simp only [evalBinopChecked, evalBinopSqlite]
  | .integer _, .null | .real _, .null =>
    simp only [evalBinopChecked, evalBinopSqlite]
  | .integer a, .integer b =>
    cases op with
    | add => exact int_int_add_agree ops a b h
    | sub => exact int_int_sub_agree ops a b h
    | mul => exact int_int_mul_agree ops a b h
    | div => exact int_int_div_agree ops a b h
    | rem => exact int_int_rem_agree ops a b h
  | .real _, .real _ =>
    -- Both modes call evalBinopRealReal
    simp only [evalBinopChecked, evalBinopSqlite]
  | .integer _, .real _ =>
    -- Both modes promote then call evalBinopRealReal
    simp only [evalBinopChecked, evalBinopSqlite]
  | .real _, .integer _ =>
    -- Both modes promote then call evalBinopRealReal
    simp only [evalBinopChecked, evalBinopSqlite]

theorem evalNeg_agree_of_no_overflow (ops : RealOps) (v : NumericValue)
    (h : ∀ e, evalNegChecked ops v ≠ .error e) :
    evalNegChecked ops v = evalNegSqlite ops v := by
  match v with
  | .null => simp only [evalNegChecked, evalNegSqlite]
  | .integer a =>
    simp only [evalNegChecked, evalNegSqlite]
    cases hc : checkedNeg a with
    | some r => rfl
    | none =>
      exfalso
      have : evalNegChecked ops (.integer a) = .error .overflow := by
        simp only [evalNegChecked, hc]
      exact h .overflow this
  | .real _ => simp only [evalNegChecked, evalNegSqlite]

/-- Full expression mode agreement. Uses term-mode pattern matching instead of
the `induction` tactic because `Expr` is a nested inductive type. -/
theorem eval_agree_of_noOverflow (ops : RealOps) (env : FunEnv) :
    (expr : Expr) → expr.noOverflow ops env →
    expr.evalChecked ops env = expr.evalSqlite ops env
  | .lit _, _ => by simp only [Expr.evalChecked, Expr.evalSqlite]
  | .binop op lhs rhs, h => by
    have ⟨h_lhs, h_rhs, h_op⟩ := h
    simp only [Expr.evalChecked, Expr.evalSqlite]
    rw [eval_agree_of_noOverflow ops env lhs h_lhs,
        eval_agree_of_noOverflow ops env rhs h_rhs]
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
    have ⟨h_op, h_neg⟩ := h
    simp only [Expr.evalChecked, Expr.evalSqlite]
    rw [eval_agree_of_noOverflow ops env operand h_op]
    split
    · next v hv =>
      apply evalNeg_agree_of_no_overflow
      intro e
      have hv_checked : operand.evalChecked ops env = .value v := by
        rw [eval_agree_of_noOverflow ops env operand h_op]; exact hv
      exact h_neg v hv_checked e
    · rfl
  | .call _name args, h => by
    have ⟨h_args, _⟩ := h
    simp only [Expr.evalChecked, Expr.evalSqlite]
    have hmaps : args.map (Expr.evalChecked ops env) = args.map (Expr.evalSqlite ops env) := by
      apply List.map_congr_left
      intro a ha
      exact eval_agree_of_noOverflow ops env a (h_args a ha)
    rw [hmaps]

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
    have ha := hargs a (List.mem_cons_self a rest)
    have hrest := fun arg hmem => hargs arg (List.mem_cons_of_mem a hmem)
    obtain ⟨v, hv⟩ := ha
    obtain ⟨ih1, ih2⟩ := ih_rest hrest
    constructor
    · simp only [List.map_cons, List.find?_cons]
      rw [hv]
      simp only
      exact ih1
    · simp only [List.map_cons, List.filterMap_cons]
      rw [hv]
      simp only [List.length_cons]
      congr 1
      exact ih2

/-- When all arguments evaluate to values and the function is not in the environment,
the call returns an unknownFunction error. The arity in the error is the number of
arguments that successfully evaluated. -/
theorem eval_unknown_function (ops : RealOps) (env : FunEnv) (name : String) (args : List Expr)
    (h : env.lookup name args.length = none)
    (hargs : ∀ arg, arg ∈ args → ∃ v, arg.evalChecked ops env = .value v) :
    ∃ n, (Expr.call name args).evalChecked ops env = .error (.unknownFunction name n) := by
  simp only [Expr.evalChecked]
  obtain ⟨hno_err, hlen⟩ := map_all_values ops env args hargs
  rw [hno_err]
  simp only
  rw [hlen, h]
  exact ⟨args.length, rfl⟩

end Silmaril.SQLite.Relational.Arithmetic.Proofs.Arithmetic
