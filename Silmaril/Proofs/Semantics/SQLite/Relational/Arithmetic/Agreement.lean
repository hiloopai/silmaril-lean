module

import Silmaril.Semantics.SQLite.Relational.Arithmetic.Defs

/-! Proofs for the arithmetic expression mode agreement theorems. -/

namespace Silmaril.SQLite.Relational.Arithmetic.Proofs.Arithmetic

open Silmaril.SQLite.Relational.Arithmetic

/-! ## Helpers for integer-integer binary operations -/

private theorem int_int_add_agree (ops : RealOps) (a b : Int64)
    (h : ∀ e, evalBinopChecked ops .add (.integer a) (.integer b) ≠ .error e ∨ e ≠ .overflow) :
    evalBinopChecked ops .add (.integer a) (.integer b) =
    evalBinopSqlite ops .add (.integer a) (.integer b) := by
  simp only [evalBinopChecked, evalBinopSqlite]
  cases hc : checkedAdd a b with
  | some r => simp [hc]
  | none =>
    exfalso
    have := h ArithError.overflow
    simp [hc] at this

private theorem int_int_sub_agree (ops : RealOps) (a b : Int64)
    (h : ∀ e, evalBinopChecked ops .sub (.integer a) (.integer b) ≠ .error e ∨ e ≠ .overflow) :
    evalBinopChecked ops .sub (.integer a) (.integer b) =
    evalBinopSqlite ops .sub (.integer a) (.integer b) := by
  simp only [evalBinopChecked, evalBinopSqlite]
  cases hc : checkedSub a b with
  | some r => simp [hc]
  | none =>
    exfalso
    have := h ArithError.overflow
    simp [hc] at this

private theorem int_int_mul_agree (ops : RealOps) (a b : Int64)
    (h : ∀ e, evalBinopChecked ops .mul (.integer a) (.integer b) ≠ .error e ∨ e ≠ .overflow) :
    evalBinopChecked ops .mul (.integer a) (.integer b) =
    evalBinopSqlite ops .mul (.integer a) (.integer b) := by
  simp only [evalBinopChecked, evalBinopSqlite]
  cases hc : checkedMul a b with
  | some r => simp [hc]
  | none =>
    exfalso
    have := h ArithError.overflow
    simp [hc] at this

private theorem int_int_div_agree (ops : RealOps) (a b : Int64)
    (h : ∀ e, evalBinopChecked ops .div (.integer a) (.integer b) ≠ .error e ∨ e ≠ .overflow) :
    evalBinopChecked ops .div (.integer a) (.integer b) =
    evalBinopSqlite ops .div (.integer a) (.integer b) := by
  simp only [evalBinopChecked, evalBinopSqlite, checkedDiv]
  split
  · -- b == 0
    simp
  · -- b ≠ 0
    next hb =>
    split
    · -- fits
      simp
    · -- doesn't fit → overflow, contradicts h
      next hf =>
      exfalso
      have := h ArithError.overflow
      simp [hb, hf] at this

private theorem int_int_rem_agree (ops : RealOps) (a b : Int64)
    (_h : ∀ e, evalBinopChecked ops .rem (.integer a) (.integer b) ≠ .error e ∨ e ≠ .overflow) :
    evalBinopChecked ops .rem (.integer a) (.integer b) =
    evalBinopSqlite ops .rem (.integer a) (.integer b) := by
  simp only [evalBinopChecked, evalBinopSqlite, checkedRem]
  split
  · -- b == 0
    simp
  · -- b ≠ 0
    simp

/-! ## Main agreement theorems -/

theorem evalBinop_agree_of_no_overflow (ops : RealOps) (op : BinOp)
    (lhs rhs : NumericValue)
    (h : ∀ e, evalBinopChecked ops op lhs rhs ≠ .error e ∨ e ≠ .overflow) :
    evalBinopChecked ops op lhs rhs = evalBinopSqlite ops op lhs rhs := by
  match lhs, rhs with
  | .null, _ => cases op <;> rfl
  | _, .null => cases lhs <;> cases op <;> rfl
  | .integer a, .integer b =>
    cases op with
    | add => exact int_int_add_agree ops a b h
    | sub => exact int_int_sub_agree ops a b h
    | mul => exact int_int_mul_agree ops a b h
    | div => exact int_int_div_agree ops a b h
    | rem => exact int_int_rem_agree ops a b h
  | .real _, .real _ => cases op <;> rfl
  | .integer a, .real b =>
    simp only [evalBinopChecked, evalBinopSqlite]
    cases hoa : ops.ofInt64 a with
    | none => rfl
    | some ra =>
      simp only [hoa]
      have h' : ∀ e, evalBinopChecked ops op (.real ra) (.real b) ≠ .error e ∨
          e ≠ .overflow := by
        intro e
        have := h e
        simp only [evalBinopChecked, hoa] at this ⊢
        exact this
      exact evalBinop_agree_of_no_overflow ops op (.real ra) (.real b) h'
  | .real a, .integer b =>
    simp only [evalBinopChecked, evalBinopSqlite]
    cases hob : ops.ofInt64 b with
    | none => rfl
    | some rb =>
      simp only [hob]
      have h' : ∀ e, evalBinopChecked ops op (.real a) (.real rb) ≠ .error e ∨
          e ≠ .overflow := by
        intro e
        have := h e
        simp only [evalBinopChecked, hob] at this ⊢
        exact this
      exact evalBinop_agree_of_no_overflow ops op (.real a) (.real rb) h'

theorem evalNeg_agree_of_no_overflow (ops : RealOps) (v : NumericValue)
    (h : ∀ e, evalNegChecked ops v ≠ .error e ∨ e ≠ .overflow) :
    evalNegChecked ops v = evalNegSqlite ops v := by
  match v with
  | .null => rfl
  | .integer a =>
    simp only [evalNegChecked, evalNegSqlite]
    cases hc : checkedNeg a with
    | some r =>
      simp only [hc]
      -- r = Int64.ofInt (-a.toInt) with the proof that it fits
      -- SQLite also computes Int64.ofInt (-a.toInt), so they agree
      simp only [checkedNeg, fitsInt64] at hc
      split at hc
      · next hf =>
        cases hc
        rfl
      · contradiction
    | none =>
      exfalso
      have := h ArithError.overflow
      simp [hc] at this
  | .real _ => rfl

theorem eval_agree_of_noOverflow (ops : RealOps) (env : FunEnv) (expr : Expr)
    (h : expr.noOverflow ops env) :
    expr.evalChecked ops env = expr.evalSqlite ops env := by
  induction expr with
  | lit _ => rfl
  | binop op lhs rhs ih_lhs ih_rhs =>
    simp only [Expr.noOverflow] at h
    obtain ⟨h_lhs, h_rhs, h_op⟩ := h
    simp only [Expr.evalChecked, Expr.evalSqlite]
    rw [ih_lhs h_lhs, ih_rhs h_rhs]
    split
    · -- both values
      next lv rv hlv hrv =>
      apply evalBinop_agree_of_no_overflow
      intro e
      have hlv_checked : lhs.evalChecked ops env = .value lv := by
        rw [ih_lhs h_lhs]; exact hlv
      have hrv_checked : rhs.evalChecked ops env = .value rv := by
        rw [ih_rhs h_rhs]; exact hrv
      exact h_op lv rv hlv_checked hrv_checked e
    · rfl
    · rfl
  | neg operand ih =>
    simp only [Expr.noOverflow] at h
    obtain ⟨h_op, h_neg⟩ := h
    simp only [Expr.evalChecked, Expr.evalSqlite]
    rw [ih h_op]
    split
    · next v hv =>
      apply evalNeg_agree_of_no_overflow
      intro e
      have hv_checked : operand.evalChecked ops env = .value v := by
        rw [ih h_op]; exact hv
      exact h_neg v hv_checked e
    · rfl
  | call name args ih =>
    simp only [Expr.noOverflow] at h
    obtain ⟨h_args, _⟩ := h
    simp only [Expr.evalChecked, Expr.evalSqlite]
    have hmaps : args.map (Expr.evalChecked ops env) = args.map (Expr.evalSqlite ops env) := by
      apply List.map_congr_left
      intro a ha
      exact ih a ha (h_args a ha)
    rw [hmaps]

/-! ## Division by zero -/

theorem evalBinop_div_by_zero_checked (ops : RealOps) (a : Int64) :
    evalBinopChecked ops .div (.integer a) (.integer 0) = .error .divisionByZero := by
  simp [evalBinopChecked, checkedDiv]

theorem evalBinop_div_by_zero_sqlite (ops : RealOps) (a : Int64) :
    evalBinopSqlite ops .div (.integer a) (.integer 0) = .error .divisionByZero := by
  simp [evalBinopSqlite]

/-! ## Unknown functions -/

/-- When all arguments evaluate to values and the function is not in the environment,
the call returns an unknownFunction error. The arity in the error is the number of
arguments that successfully evaluated. -/
theorem eval_unknown_function (ops : RealOps) (env : FunEnv) (name : String) (args : List Expr)
    (h : env.lookup name args.length = none)
    (hargs : ∀ arg, arg ∈ args → ∃ v, arg.evalChecked ops env = .value v) :
    ∃ n, (Expr.call name args).evalChecked ops env = .error (.unknownFunction name n) := by
  simp only [Expr.evalChecked]
  -- All args evaluate to values, so find? returns none
  -- We prove this by induction on args.
  suffices key : ∀ args',
      (∀ arg, arg ∈ args' → ∃ v, arg.evalChecked ops env = .value v) →
      (args'.map (Expr.evalChecked ops env)).find?
        (fun r => match r with | .error _ => true | _ => false) = none ∧
      (args'.map (Expr.evalChecked ops env)).filterMap
        (fun r => match r with | .value v => some v | _ => none) |>.length = args'.length by
    obtain ⟨hno_err, hlen⟩ := key args hargs
    rw [hno_err]
    simp only
    rw [hlen, h]
    exact ⟨args.length, rfl⟩
  intro args' hargs'
  induction args' with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih_rest =>
    have ha := hargs' a (List.mem_cons_self a rest)
    have hrest := fun arg hmem => hargs' arg (List.mem_cons_of_mem a hmem)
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

end Silmaril.SQLite.Relational.Arithmetic.Proofs.Arithmetic
