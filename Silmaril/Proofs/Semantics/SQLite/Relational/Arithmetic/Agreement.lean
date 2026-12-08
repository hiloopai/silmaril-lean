module

import Silmaril.Semantics.SQLite.Relational.Arithmetic.Defs

/-! Proofs for the arithmetic expression mode agreement theorems.

The hypothesis was strengthened from "no overflow errors" to "no errors at all" in
checked mode. This is necessary because SQLite mode returns NULL for division by zero
(not an error) and promotes `minValue / -1` to REAL (not an error), so the modes
disagree on those cases too.

Both `evalBinopChecked` and `evalBinopSqlite` share `evalBinopRealReal` for real-real
and mixed-type promotion cases, so agreement on those branches is definitional.

**Note on proof strategy:**

* `Expr.noOverflow` is an inductive predicate, so proofs are destructured by
  pattern matching on the constructor.

* `Expr.evalChecked` and `Expr.evalSqlite` use well-founded recursion. The
  auto-generated equation lemma is a single fixpoint unfolding; `simp only`
  replaces the function call with the fixpoint body, leaving recursive calls in
  fixpoint form (not the function name). To get per-constructor equation lemmas
  with recursive calls expressed as the function name, we prove them manually
  with `unfold` (which applies the equation lemma and WHNF-normalizes, iota-
  reducing on constructor arguments). The main theorem then rewrites with these
  lemmas via `rw`, preserving recursive calls as function applications. -/

namespace Silmaril.SQLite.Relational.Arithmetic.Proofs.Arithmetic

open Silmaril.SQLite.Relational.Arithmetic

/-! ## Equation lemmas for recursive evaluation functions

These are proved using the `unfold` tactic, which applies the auto-generated equation
lemma and then WHNF-normalizes. For constructor arguments (e.g. `.binop op lhs rhs`),
the outer match iota-reduces to the specific branch. The resulting goal has recursive
calls expressed using the function name (not the fixpoint), matching the RHS exactly. -/

private theorem evalChecked_binop {ops : RealOps} {env : FunEnv}
    {op : BinOp} {lhs rhs : Expr} :
    Expr.evalChecked ops env (.binop op lhs rhs) =
    match lhs.evalChecked ops env, rhs.evalChecked ops env with
    | .value lv, .value rv => evalBinopChecked ops op lv rv
    | .error e, _ => .error e
    | .value _, .error e => .error e := by
  unfold Expr.evalChecked

private theorem evalSqlite_binop {ops : RealOps} {env : FunEnv}
    {op : BinOp} {lhs rhs : Expr} :
    Expr.evalSqlite ops env (.binop op lhs rhs) =
    match lhs.evalSqlite ops env, rhs.evalSqlite ops env with
    | .value lv, .value rv => evalBinopSqlite ops op lv rv
    | .error e, _ => .error e
    | .value _, .error e => .error e := by
  unfold Expr.evalSqlite

private theorem evalChecked_neg {ops : RealOps} {env : FunEnv} {operand : Expr} :
    Expr.evalChecked ops env (.neg operand) =
    match operand.evalChecked ops env with
    | .value v => evalNegChecked ops v
    | .error e => .error e := by
  unfold Expr.evalChecked

private theorem evalSqlite_neg {ops : RealOps} {env : FunEnv} {operand : Expr} :
    Expr.evalSqlite ops env (.neg operand) =
    match operand.evalSqlite ops env with
    | .value v => evalNegSqlite ops v
    | .error e => .error e := by
  unfold Expr.evalSqlite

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
      | none => .error (.unknownFunction name values.length) := by
  unfold Expr.evalChecked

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
      | none => .error (.unknownFunction name values.length) := by
  unfold Expr.evalSqlite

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
  have hb : (b == 0) = false := by
    cases h' : (b == 0) with
    | false => rfl
    | true => exact absurd (by simp [evalBinopChecked, checkedDiv, h']) (h .divisionByZero)
  have hf : fitsInt64 (a.toInt.tdiv b.toInt) = true := by
    cases h' : fitsInt64 (a.toInt.tdiv b.toInt) with
    | true => rfl
    | false => exact absurd (by simp [evalBinopChecked, checkedDiv, hb, h']) (h .overflow)
  cases hm : a == Int64.minValue && b == Int64.ofInt (-1) with
  | false =>
    simp [evalBinopChecked, evalBinopSqlite, checkedDiv, hb, hf]
    intro ha hb'
    simp [ha, hb'] at hm
  | true =>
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
  have hb : (b == 0) = false := by
    cases h' : (b == 0) with
    | false => rfl
    | true => exact absurd (by simp [evalBinopChecked, checkedRem, h']) (h .divisionByZero)
  simp [evalBinopChecked, evalBinopSqlite, checkedRem, hb]

/-! ## Main agreement theorems -/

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

/-- Full expression mode agreement. -/
theorem eval_agree_of_noOverflow (ops : RealOps) (env : FunEnv) :
    (expr : Expr) → expr.noOverflow ops env →
    expr.evalChecked ops env = expr.evalSqlite ops env
  | .lit _, .lit _ => rfl
  | .binop op lhs rhs, .binop _ _ _ h_lhs h_rhs h_op => by
    rw [evalChecked_binop, evalSqlite_binop,
        eval_agree_of_noOverflow ops env lhs h_lhs,
        eval_agree_of_noOverflow ops env rhs h_rhs]
    split
    · next lv rv hlv hrv =>
      apply evalBinop_agree_of_no_overflow
      intro e
      have hlv_checked : lhs.evalChecked ops env = .value lv := by
        rw [eval_agree_of_noOverflow ops env lhs h_lhs]; exact hlv
      have hrv_checked : rhs.evalChecked ops env = .value rv := by
        rw [eval_agree_of_noOverflow ops env rhs h_rhs]; exact hrv
      exact h_op lv rv hlv_checked hrv_checked e
    · rfl
    · rfl
  | .neg operand, .neg _ h_op h_neg => by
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
  | .call _name args, .call _ _ h_args => by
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

theorem evalBinop_div_by_zero_sqlite (ops : RealOps) (a : Int64) :
    evalBinopSqlite ops .div (.integer a) (.integer 0) = .value .null := by
  simp [evalBinopSqlite]

/-! ## Unknown functions -/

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
    · simp only [List.map_cons, List.filterMap_cons, hv, List.length_cons]
      congr 1

theorem eval_unknown_function (ops : RealOps) (env : FunEnv) (name : String) (args : List Expr)
    (h : env.lookup name args.length = none)
    (hargs : ∀ arg, arg ∈ args → ∃ v, arg.evalChecked ops env = .value v) :
    ∃ n, (Expr.call name args).evalChecked ops env = .error (.unknownFunction name n) := by
  rw [evalChecked_call]
  obtain ⟨hno_err, hlen⟩ := map_all_values ops env args hargs
  simp only [hno_err, hlen, h]
  exact ⟨args.length, rfl⟩

end Silmaril.SQLite.Relational.Arithmetic.Proofs.Arithmetic
