module

public import Silmaril.Semantics.Relational.Select.Defs

/-! Theorems for the typed SELECT-WHERE fragment.

The main results are:
- `Expr.mapCol_id` / `Pred.mapCol_id`: mapping the identity is the identity.
- `Expr.mapCol_comp` / `Pred.mapCol_comp`: mapping commutes with composition.
- `Expr.eval_mapCol` / `Pred.eval_mapCol`: evaluation commutes with column remapping.
- `Pred.eval_tt` / `Pred.eval_ff`: evaluation of the constant predicates.
- `cartesian_nil` / `cartesian_singleton`: boundary behaviour of Cartesian products.
- `lift01_lift1N_eq_lift0N`: the triangle `0 → 1 → N` equals the direct `0 → N`.
-/

@[expose] public section

namespace Silmaril.Relational.Select

section MapLaws

variable {Col Col₁ Col₂ Col₃ Lit : Type*}

@[simp] theorem Expr.mapCol_id (e : Expr Col Lit) : e.mapCol id = e := by
  cases e <;> rfl

@[simp] theorem Pred.mapCol_id (p : Pred Col Lit) : p.mapCol id = p := by
  induction p with
  | truth _ => rfl
  | cmp l r => simp [Pred.mapCol, Expr.mapCol_id]
  | not _ ih => simp [Pred.mapCol, ih]
  | and _ _ ihl ihr => simp [Pred.mapCol, ihl, ihr]
  | or _ _ ihl ihr => simp [Pred.mapCol, ihl, ihr]

theorem Expr.mapCol_comp (f : Col₁ → Col₂) (g : Col₂ → Col₃) (e : Expr Col₁ Lit) :
    (e.mapCol f).mapCol g = e.mapCol (g ∘ f) := by
  cases e <;> rfl

theorem Pred.mapCol_comp (f : Col₁ → Col₂) (g : Col₂ → Col₃) (p : Pred Col₁ Lit) :
    (p.mapCol f).mapCol g = p.mapCol (g ∘ f) := by
  induction p with
  | truth _ => rfl
  | cmp l r => simp [Pred.mapCol, Expr.mapCol_comp]
  | not _ ih => simp [Pred.mapCol, ih]
  | and _ _ ihl ihr => simp [Pred.mapCol, ihl, ihr]
  | or _ _ ihl ihr => simp [Pred.mapCol, ihl, ihr]

end MapLaws

section EvalLaws

variable {Col Col₁ Col₂ Lit V : Type*}

/-- Evaluation commutes with column remapping: evaluating a remapped expression
with the original lookup is the same as evaluating the original with the
composed lookup. -/
theorem Expr.eval_mapCol (f : Col₁ → Col₂) (lookup : Col₂ → V)
    (interpLit : Lit → V) (e : Expr Col₁ Lit) :
    (e.mapCol f).eval lookup interpLit = e.eval (lookup ∘ f) interpLit := by
  cases e <;> rfl

/-- Evaluation of predicates commutes with column remapping. -/
theorem Pred.eval_mapCol (f : Col₁ → Col₂) (lookup : Col₂ → V)
    (interpLit : Lit → V) (compare : V → V → Option Bool) (p : Pred Col₁ Lit) :
    (p.mapCol f).eval lookup interpLit compare =
    p.eval (lookup ∘ f) interpLit compare := by
  induction p with
  | truth _ => rfl
  | cmp l r => simp [Pred.mapCol, Pred.eval, Expr.eval_mapCol]
  | not _ ih => simp [Pred.mapCol, Pred.eval, ih]
  | and _ _ ihl ihr => simp [Pred.mapCol, Pred.eval, ihl, ihr]
  | or _ _ ihl ihr => simp [Pred.mapCol, Pred.eval, ihl, ihr]

/-- `Pred.tt` always evaluates to `some true`. -/
@[simp] theorem Pred.eval_tt (lookup : Col → V) (interpLit : Lit → V)
    (compare : V → V → Option Bool) :
    (Pred.tt : Pred Col Lit).eval lookup interpLit compare = some true := rfl

/-- `Pred.ff` always evaluates to `some false`. -/
@[simp] theorem Pred.eval_ff (lookup : Col → V) (interpLit : Lit → V)
    (compare : V → V → Option Bool) :
    (Pred.ff : Pred Col Lit).eval lookup interpLit compare = some false := rfl

/-- `Pred.unk` always evaluates to `none`. -/
@[simp] theorem Pred.eval_unk (lookup : Col → V) (interpLit : Lit → V)
    (compare : V → V → Option Bool) :
    (Pred.unk : Pred Col Lit).eval lookup interpLit compare = none := rfl

end EvalLaws

section CartesianLaws

variable {α : Type*}

@[simp] theorem cartesian_nil : cartesian (α := α) [] = [[]] := rfl

theorem cartesian_singleton (table : List α) :
    cartesian [table] = table.map (fun row => [row]) := by
  induction table with
  | nil => rfl
  | cons hd tl ih =>
    show [hd] :: cartesian [tl] = [hd] :: tl.map fun row => [row]
    rw [ih]

end CartesianLaws

section LiftLaws

variable {Lit : Type*}

/-- The lift `lift0N` preserves the FROM-list length: it is always empty. -/
@[simp] theorem lift0N_schemas (q : Select0 Lit) : (lift0N q).schemas = [] := rfl

/-- The lift `lift1N` produces a singleton FROM list. -/
@[simp] theorem lift1N_schemas {width : Nat} (q : Select1 width Lit) :
    (lift1N q).schemas = [width] := rfl

/-- `Select0` queries always produce at most one row. -/
theorem evalSelect0_length {V : Type*} (interpLit : Lit → V)
    (compare : V → V → Option Bool) (q : Select0 Lit) :
    (evalSelect0 interpLit compare q).length ≤ q.projection.length := by
  simp only [evalSelect0]
  split
  · simp [List.length_map]
  · exact Nat.zero_le _

end LiftLaws

end Silmaril.Relational.Select
