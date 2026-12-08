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

**Note on proof strategy:**

Non-recursive functions (`evalBinopChecked`, `evalBinopSqlite`, etc.) have auto-generated
equation lemmas and work with `simp only [f]`.

The recursive functions `Expr.evalChecked` and `Expr.evalSqlite` use WF-recursion over
a nested inductive and lack auto-generated per-constructor equation lemmas. Direct `rfl`,
`change`, and `simp only [f]` all fail because the kernel cannot reduce through the WF
fixpoint. We prove per-constructor equation lemmas using `unfold` (which delta-reduces to
`WellFounded.fix`) followed by `rw [WellFounded.fix_eq]` **at the top level** (not inside
`conv` — the conv focus strips the final argument that `fix_eq` needs to match).

Both `unfold` and `rw [fix_eq]` apply at the top level, which unfolds ALL occurrences
of the function (including those in the RHS). After `fix_eq` rewrites the LHS fixpoint,
the RHS occurrences are also in `WellFounded.fix` form, so both sides are definitionally
equal and `rw` closes the goal.

For `.call`, the WF compiler transforms `args.map (Expr.f ops env)` into
`args.attach.map (fun ⟨a, _⟩ => ...)`, so the equation lemma RHS must use `attach.map`.
Downstream code converts back with `List.attach_map_val`.

`match` expressions in equation lemma types must be parenthesized to prevent the Lean
parser from consuming the theorem's `:= by` as part of the last match arm.

`Expr.noOverflow` is an *inductive predicate* (not recursive), so its constructors can
be matched directly in the term-mode recursion without equation lemmas. -/

namespace Silmaril.SQLite.Relational.Arithmetic.Proofs.Arithmetic

open Silmaril.SQLite.Relational.Arithmetic

/-! ## Equation lemmas for `Expr.evalChecked` and `Expr.evalSqlite`

For `.lit`: `unfold` at the top level + `rw [WellFounded.fix_eq]` closes the goal
(the kernel auto-verifies `body (.lit v) selfRef ≡ .value (NumericValue.ofSql v)`).

For `.binop`, `.neg`, `.call`: `unfold` + `rw [WellFounded.fix_eq]` leaves an unsolved
goal because the body applied to a constructor is not auto-reduced. `dsimp only` performs
iota/beta/zeta reduction: selects the constructor branch, applies the self-reference, and
beta-reduces `selfRef x h` to `WellFounded.fix proof body x`. Then `rfl` closes because
both sides have identical `fix proof body` applications. (`conv_lhs` is not available:
the import chain goes through Init only.) -/

-- .lit: no recursive calls, so unfold + fix_eq closes the goal immediately
private theorem evalChecked_lit {ops : RealOps} {env : FunEnv} {v : SqlValue} :
    Expr.evalChecked ops env (.lit v) = .value (NumericValue.ofSql v) := by
  unfold Expr.evalChecked
  rw [WellFounded.fix_eq]

private theorem evalSqlite_lit {ops : RealOps} {env : FunEnv} {v : SqlValue} :
    Expr.evalSqlite ops env (.lit v) = .value (NumericValue.ofSql v) := by
  unfold Expr.evalSqlite
  rw [WellFounded.fix_eq]

-- .binop: `conv => lhs; unfold` restricts delta-reduction to the LHS (preserving the
-- RHS references to `Expr.evalChecked`/`Expr.evalSqlite`). `rw [fix_eq]` at top level
-- unrolls the LHS fixpoint. `dsimp only` performs iota/beta reduction on the body
-- (selecting the `.binop` branch and applying the self-reference). `rfl` closes by
-- delta-equating `WellFounded.fix proof body x ≡ Expr.f ops env x`.
-- Match on RHS must be parenthesized so `:= by` is not consumed by the last arm.
private theorem evalChecked_binop {ops : RealOps} {env : FunEnv}
    {op : BinOp} {lhs rhs : Expr} :
    Expr.evalChecked ops env (.binop op lhs rhs) =
    (match lhs.evalChecked ops env, rhs.evalChecked ops env with
    | .value lv, .value rv => evalBinopChecked ops op lv rv
    | .error e, _ => .error e
    | .value _, .error e => .error e) := by
  conv => lhs; unfold Expr.evalChecked
  rw [WellFounded.fix_eq]
  dsimp only
  rfl

private theorem evalSqlite_binop {ops : RealOps} {env : FunEnv}
    {op : BinOp} {lhs rhs : Expr} :
    Expr.evalSqlite ops env (.binop op lhs rhs) =
    (match lhs.evalSqlite ops env, rhs.evalSqlite ops env with
    | .value lv, .value rv => evalBinopSqlite ops op lv rv
    | .error e, _ => .error e
    | .value _, .error e => .error e) := by
  conv => lhs; unfold Expr.evalSqlite
  rw [WellFounded.fix_eq]
  dsimp only
  rfl

-- .neg: same approach
private theorem evalChecked_neg {ops : RealOps} {env : FunEnv} {operand : Expr} :
    Expr.evalChecked ops env (.neg operand) =
    (match operand.evalChecked ops env with
    | .value v => evalNegChecked ops v
    | .error e => .error e) := by
  conv => lhs; unfold Expr.evalChecked
  rw [WellFounded.fix_eq]
  dsimp only
  rfl

private theorem evalSqlite_neg {ops : RealOps} {env : FunEnv} {operand : Expr} :
    Expr.evalSqlite ops env (.neg operand) =
    (match operand.evalSqlite ops env with
    | .value v => evalNegSqlite ops v
    | .error e => .error e) := by
  conv => lhs; unfold Expr.evalSqlite
  rw [WellFounded.fix_eq]
  dsimp only
  rfl

-- .call: WF compiler transforms args.map into args.attach.map, so the equation
-- lemma RHS must use attach.map. Downstream code uses List.attach_map_val to convert.
-- Explicit EvalResult qualifiers avoid dot-notation resolution failures inside the
-- parenthesized let/match (Lean loses the expected type for `.error` patterns).
private theorem evalChecked_call {ops : RealOps} {env : FunEnv}
    {name : String} {args : List Expr} :
    Expr.evalChecked ops env (.call name args) =
    (let results := args.attach.map (fun ⟨a, _⟩ => a.evalChecked ops env)
    match results.find? (fun r => match r with | EvalResult.error _ => true | _ => false) with
    | some (EvalResult.error e) => EvalResult.error e
    | _ =>
      let values := results.filterMap (fun r =>
        match r with | EvalResult.value v => some v | _ => none)
      match env.lookup name values.length with
      | some impl => impl.eval values
      | none => EvalResult.error (ArithError.unknownFunction name values.length)) := by
  conv => lhs; unfold Expr.evalChecked
  rw [WellFounded.fix_eq]
  dsimp only
  rfl

private theorem evalSqlite_call {ops : RealOps} {env : FunEnv}
    {name : String} {args : List Expr} :
    Expr.evalSqlite ops env (.call name args) =
    (let results := args.attach.map (fun ⟨a, _⟩ => a.evalSqlite ops env)
    match results.find? (fun r => match r with | EvalResult.error _ => true | _ => false) with
    | some (EvalResult.error e) => EvalResult.error e
    | _ =>
      let values := results.filterMap (fun r =>
        match r with | EvalResult.value v => some v | _ => none)
      match env.lookup name values.length with
      | some impl => impl.eval values
      | none => EvalResult.error (ArithError.unknownFunction name values.length)) := by
  conv => lhs; unfold Expr.evalSqlite
  rw [WellFounded.fix_eq]
  dsimp only
  rfl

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

/-- Full expression mode agreement. Uses term-mode pattern matching instead of
the `induction` tactic because `Expr` is a nested inductive type. The second
argument pattern-matches the inductive `Expr.noOverflow` directly. -/
theorem eval_agree_of_noOverflow (ops : RealOps) (env : FunEnv) :
    (expr : Expr) → expr.noOverflow ops env →
    expr.evalChecked ops env = expr.evalSqlite ops env
  | .lit _, _ => by rw [evalChecked_lit, evalSqlite_lit]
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
    -- Convert attach.map back to map for the congr proof
    simp only [List.attach_map_val]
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
  simp only [List.attach_map_val]
  obtain ⟨hno_err, hlen⟩ := map_all_values ops env args hargs
  simp only [hno_err, hlen, h]
  exact ⟨args.length, rfl⟩

end Silmaril.SQLite.Relational.Arithmetic.Proofs.Arithmetic
