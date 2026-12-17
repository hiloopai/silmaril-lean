module

public import Silmaril.Semantics.Relational.Select.Defs

/-! Theorems for the typed SELECT-WHERE fragment.

This fragment does not claim total SQLite conformance. The theorems establish
evaluator agreement between the three arity levels only for the supported
SELECT-WHERE subset. Extensions (arithmetic, aggregation, subqueries) and
conformance with the scoped AST (#9815) or execution limits (#9822) are
separate follow-ups.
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

theorem Expr.eval_mapCol (f : Col₁ → Col₂) (lookup : Col₂ → V)
    (interpLit : Lit → V) (e : Expr Col₁ Lit) :
    (e.mapCol f).eval lookup interpLit = e.eval (lookup ∘ f) interpLit := by
  cases e <;> rfl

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

@[simp] theorem Pred.eval_tt (lookup : Col → V) (interpLit : Lit → V)
    (compare : V → V → Option Bool) :
    (Pred.tt : Pred Col Lit).eval lookup interpLit compare = some true := rfl

@[simp] theorem Pred.eval_ff (lookup : Col → V) (interpLit : Lit → V)
    (compare : V → V → Option Bool) :
    (Pred.ff : Pred Col Lit).eval lookup interpLit compare = some false := rfl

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

@[simp] theorem lift0N_schemas (q : Select0 Lit) : (lift0N q).schemas = [] := rfl

@[simp] theorem lift1N_schemas {width : Nat} (q : Select1 width Lit) :
    (lift1N q).schemas = [width] := rfl

end LiftLaws

/-! ### Cross-arity evaluator agreement -/

section Agreement

variable {Lit V : Type*} [Inhabited V]

/-- **0→N agreement**: evaluating `lift0N q` via `evalSelectN` on the empty
FROM-table list produces the same result as `evalSelect0 q`.

The empty product `cartesian [] = [[]]` supplies one product row with zero
tables. The lifted predicate uses `Pred.mapCol Empty.elim`, which
`eval_mapCol` factors back to the original `Empty`-indexed predicate.
The column lookup is vacuous (both `QualifiedRef []` and `Empty` are empty),
so `funext_empty` closes the gap. Zero rows (predicate fails) vs one row
of projected literals (predicate succeeds) is preserved. -/
theorem eval_lift0N (interpLit : Lit → V) (compare : V → V → Option Bool)
    (q : Select0 Lit) :
    evalSelectN interpLit compare (lift0N q) [] =
    evalSelect0 interpLit compare q := by
  simp only [evalSelectN, evalSelect0, lift0N, cartesian,
    List.filter_cons, List.filter_nil]
  -- The predicate result agrees.
  have hpred : ((q.predicate.mapCol Empty.elim).eval
      (lookupColN (V := V) [] []) interpLit compare == some true) =
      (q.predicate.eval (Col := Empty) Empty.elim interpLit compare == some true) := by
    congr 1; rw [Pred.eval_mapCol]; congr 1; exact funext_empty _ _
  rw [hpred]
  -- Now both sides share the same `if` condition.
  split_ifs with _h
  · -- true: show projections agree
    simp only [List.map_cons, List.map_nil, List.map_map, List.cons.injEq, and_true]
    exact List.map_congr_left fun e _ => by cases e with
      | col ref => exact Empty.elim ref
      | lit _ => rfl
  · rfl

/-- Lookup agreement for the 1→N embedding. -/
private theorem lift1N_lookup_eq {width : Nat} (row : List V)
    (ref : QualifiedRef [width]) :
    lookupColN [row] [width] ref = row.getD ref.columnIndex.val default :=
  lookupColN_singleton row width ref

/-- Predicate evaluation agreement for 1→N on a single row.

After unfolding `lift1N` and applying `Pred.eval_mapCol`, the column lookup
composition `lookupColN [row] [width] ∘ (fun col => ⟨⟨0, _⟩, col⟩)` is
definitionally equal to `fun col => row.getD col.val default`. -/
private theorem lift1N_pred_eval {width : Nat}
    (interpLit : Lit → V) (compare : V → V → Option Bool)
    (q : Select1 width Lit) (row : List V) :
    (lift1N q).predicate.eval (lookupColN [row] [width]) interpLit compare =
    q.predicate.eval (fun col => row.getD col.val default) interpLit compare := by
  simp only [lift1N, Pred.eval_mapCol]; congr

/-- Projection evaluation agreement for 1→N on a single row.

Similarly to `lift1N_pred_eval`, after unfolding `lift1N` and applying
`Expr.eval_mapCol` element-wise, the lookup composition reduces
definitionally. -/
private theorem lift1N_proj_eval {width : Nat}
    (interpLit : Lit → V) (q : Select1 width Lit) (row : List V) :
    (lift1N q).projection.map (fun e => e.eval (lookupColN [row] [width]) interpLit) =
    q.projection.map (fun e => e.eval (fun col => row.getD col.val default) interpLit) := by
  simp only [lift1N, List.map_map]
  apply List.map_congr_left; intro e _; cases e <;> rfl

/-- **1→N agreement**: evaluating `lift1N q` via `evalSelectN` on a singleton
FROM-table list produces the same result as `evalSelect1Flat q`. -/
theorem eval_lift1N {width : Nat}
    (interpLit : Lit → V) (compare : V → V → Option Bool)
    (q : Select1 width Lit) (table : List (List V)) :
    evalSelectN interpLit compare (lift1N q) [table] =
    evalSelect1Flat interpLit compare q table := by
  simp only [evalSelectN, evalSelect1Flat, lift1N_schemas]
  rw [cartesian_singleton]
  induction table with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.filter_cons]
    -- The predicate agrees on `hd`.
    rw [show ((lift1N q).predicate.eval (lookupColN [hd] [width]) interpLit compare == some true) =
        (q.predicate.eval (fun col => hd.getD col.val default) interpLit compare == some true) from
      congrArg (· == some true) (lift1N_pred_eval interpLit compare q hd)]
    split_ifs with _h
    · -- predicate keeps hd: head and tail agree
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨lift1N_proj_eval interpLit q hd, ih⟩
    · -- predicate drops hd
      exact ih

/-- **`lift01` per-row behaviour**: the lifted predicate evaluates to the
same constant result on every input row, since all column references are
vacuously eliminated from `Empty`. -/
theorem lift01_pred_const {width : Nat}
    (interpLit : Lit → V) (compare : V → V → Option Bool)
    (q : Select0 Lit) (row : List V) :
    (lift01 (width := width) q).predicate.eval
      (fun col => row.getD col.val default) interpLit compare =
    q.predicate.eval (Col := Empty) Empty.elim interpLit compare := by
  show (q.predicate.mapCol Empty.elim).eval _ interpLit compare = _
  rw [Pred.eval_mapCol]
  congr 1; exact funext_empty _ _

/-- **`lift01` constant projection**: the lifted projection evaluates to the
same constant values on every input row. -/
theorem lift01_proj_const {width : Nat}
    (interpLit : Lit → V) (_q : Select0 Lit) (row : List V)
    (e : Expr Empty Lit) :
    (e.mapCol (Col₂ := Fin width) Empty.elim).eval
      (fun col => row.getD col.val default) interpLit =
    e.eval Empty.elim interpLit := by
  rw [Expr.eval_mapCol]
  congr 1; exact funext_empty _ _

end Agreement

end Silmaril.Relational.Select
