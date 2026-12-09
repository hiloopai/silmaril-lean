module

public import Silmaril.Semantics.SQLite.Relational.Substitution.Defs

/-! Proofs for the substitution laws. These are the internal proof bodies
referenced by the public theorem file (`Thms.lean`). Names use a `_proof`
suffix so they do not shadow the public names in the header. -/

public section
namespace Silmaril.SQLite.Relational.Substitution.Proofs

open Silmaril.SQLite.Relational (SqlValue)
open Silmaril.SQLite.Relational.Substitution

-- ============================================================
-- § 1. Rename laws
-- ============================================================

theorem rename_id_proof {P : Type} (e : Expr P) : e.rename id = e := by
  induction e with
  | litValue _ | column _ | param _ => rfl
  | isNull e ih | not e ih => simp [Expr.rename, ih]
  | comp op l r ihl ihr | logic op l r ihl ihr | arith op l r ihl ihr =>
    simp [Expr.rename, ihl, ihr]

theorem rename_comp_proof {P Q R : Type} (f : P → Q) (g : Q → R) (e : Expr P) :
    (e.rename f).rename g = e.rename (g ∘ f) := by
  induction e with
  | litValue _ | column _ | param _ => rfl
  | isNull e ih | not e ih => simp [Expr.rename, ih]
  | comp op l r ihl ihr | logic op l r ihl ihr | arith op l r ihl ihr =>
    simp [Expr.rename, ihl, ihr]

-- ============================================================
-- § 2. Close-inject round trip
-- ============================================================

theorem close_inject_proof {P : Type} (e : ClosedExpr) (env : Env P) :
    (Expr.inject e).close env = e := by
  induction e with
  | litValue _ | column _ => rfl
  | param e => exact e.elim
  | isNull e ih | not e ih => simp [Expr.inject, Expr.close, ih]
  | comp op l r ihl ihr | logic op l r ihl ihr | arith op l r ihl ihr =>
    simp [Expr.inject, Expr.close, ihl, ihr]

-- ============================================================
-- § 3. The statement/evaluator law (expression level)
-- ============================================================

/-- Helper: `evalWith` respects pointwise equal resolvers on the same expression. -/
private theorem evalWith_congr {P : Type} (f g : P → SqlValue)
    (h : ∀ p, f p = g p) (row : RowEnv) (e : Expr P) :
    e.evalWith f row = e.evalWith g row := by
  induction e with
  | litValue _ | column _ => rfl
  | param name => simp only [Expr.evalWith, h name]
  | isNull e ih => simp only [Expr.evalWith]; rw [ih]
  | not e ih => simp only [Expr.evalWith]; rw [ih]
  | comp _ l r ihl ihr =>
    simp only [Expr.evalWith]; rw [ihl]
    split <;> [rfl; rw [ihr]]
  | logic _ l r ihl ihr =>
    simp only [Expr.evalWith]; rw [ihl]
    split <;> [rfl; rw [ihr]]
  | arith _ l r ihl ihr =>
    simp only [Expr.evalWith]; rw [ihl]
    split <;> [rfl; rw [ihr]]

/-- The core substitution-evaluation commutation: evaluating a closed expression
produced by `close env e` against a row is the same as evaluating the
parameterized `e` with `env` and the same row.

Frame assumption: the row environment is identical in both evaluations
(snapshot isolation within a single step). -/
theorem eval_close_eq_evalParameterized_proof {P : Type} (env : Env P) (row : RowEnv)
    (e : Expr P) :
    (e.close env).evalWith Empty.elim row = e.evalWith env row := by
  induction e with
  | litValue _ => rfl
  | column _ => rfl
  | param name => rfl
  | isNull e ih =>
    simp only [Expr.close, Expr.evalWith]
    rw [ih]
  | not e ih =>
    simp only [Expr.close, Expr.evalWith]
    rw [ih]
  | comp op l r ihl ihr =>
    simp only [Expr.close, Expr.evalWith]
    rw [ihl]
    split <;> try rfl
    rw [ihr]
  | logic op l r ihl ihr =>
    simp only [Expr.close, Expr.evalWith]
    rw [ihl]
    split <;> try rfl
    rw [ihr]
  | arith op l r ihl ihr =>
    simp only [Expr.close, Expr.evalWith]
    rw [ihl]
    split <;> try rfl
    rw [ihr]

-- ============================================================
-- § 4. Statement-level law
-- ============================================================

theorem eval_close_selectWhere_proof {P : Type} (env : Env P) (db : DbSnapshot)
    (stmt : SelectWhere P) :
    (stmt.close env).eval db = stmt.evalParameterized env db := by
  simp only [SelectWhere.evalParameterized]

-- ============================================================
-- § 5. Identity substitution
-- ============================================================

theorem substPartial_empty_proof {P : Type} [DecidableEq P] (e : Expr P) :
    e.substPartial (fun _ => none) = e := by
  induction e with
  | litValue _ | column _ | param _ => rfl
  | isNull e ih | not e ih => simp [Expr.substPartial, ih]
  | comp op l r ihl ihr | logic op l r ihl ihr | arith op l r ihl ihr =>
    simp [Expr.substPartial, ihl, ihr]

-- ============================================================
-- § 6. Composition: close after rename = close with composed env
-- ============================================================

theorem close_rename_proof {P Q : Type} (f : P → Q) (env : Env Q) (e : Expr P) :
    (e.rename f).close env = e.close (env ∘ f) := by
  induction e with
  | litValue _ | column _ | param _ => rfl
  | isNull e ih | not e ih => simp [Expr.rename, Expr.close, ih]
  | comp op l r ihl ihr | logic op l r ihl ihr | arith op l r ihl ihr =>
    simp [Expr.rename, Expr.close, ihl, ihr]

-- ============================================================
-- § 7. Evaluation under induced environment
-- ============================================================

/-- When `f : P → Q` is a parameter renaming and `envQ ∘ f = envP`, evaluating
the renamed expression under `envQ` agrees with evaluating the original under
`envP`. -/
theorem evalParameterized_rename_proof {P Q : Type} (f : P → Q) (envQ : Env Q) (envP : Env P)
    (compatible : envQ ∘ f = envP) (row : RowEnv) (e : Expr P) :
    (e.rename f).evalWith envQ row = e.evalWith envP row := by
  induction e with
  | litValue _ => rfl
  | column _ => rfl
  | param name =>
    simp only [Expr.rename, Expr.evalWith]
    exact congrArg (Except.ok ·) (congrFun compatible name)
  | isNull e ih =>
    simp only [Expr.rename, Expr.evalWith]
    rw [ih]
  | not e ih =>
    simp only [Expr.rename, Expr.evalWith]
    rw [ih]
  | comp op l r ihl ihr =>
    simp only [Expr.rename, Expr.evalWith]
    rw [ihl]
    split <;> try rfl
    rw [ihr]
  | logic op l r ihl ihr =>
    simp only [Expr.rename, Expr.evalWith]
    rw [ihl]
    split <;> try rfl
    rw [ihr]
  | arith op l r ihl ihr =>
    simp only [Expr.rename, Expr.evalWith]
    rw [ihl]
    split <;> try rfl
    rw [ihr]

-- ============================================================
-- § 8. Closed expression evaluation is parameter-independent
-- ============================================================

theorem closed_eval_independent_proof (e : ClosedExpr) (env₁ env₂ : Env Empty) (row : RowEnv) :
    e.evalWith env₁ row = e.evalWith env₂ row :=
  evalWith_congr env₁ env₂ (fun p => p.elim) row e

end Silmaril.SQLite.Relational.Substitution.Proofs
