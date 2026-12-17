module

public import Silmaril.Semantics.SQLite.Relational.SelectWhere.Defs
public import Silmaril.Semantics.SQLite.Relational.Observation.Thms

/-!
# Commuting diagrams for the executable SELECT-WHERE fragment

The headline results are `eval_lift1N` and `eval_lift2N`. They are
parameterized by scalar meanings, compare whole answers (ordered labels plus
bag rows) and defined evaluator errors, and do not assert native CLI or
byte/catalog adequacy.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.SelectWhere

open Silmaril.SQLite.Relational (SqlValue)
open Silmaril.Relational (ResultRows)

namespace SqlTruth

/-- SQL `NOT` is the shared K3 negation, not a Boolean or lattice complement. -/
theorem not_eq_k3_neg (truth : SqlTruth) :
    SqlTruth.not truth = Silmaril.Logic.ManyValued.K3.neg truth := rfl

/-- SQL `AND` is the shared K3 truth-order conjunction. -/
theorem and_eq_k3_conj (left right : SqlTruth) :
    SqlTruth.and left right = Silmaril.Logic.ManyValued.K3.conj left right := rfl

/-- SQL `AND` is truth-order meet. -/
theorem and_eq_inf (left right : SqlTruth) : SqlTruth.and left right = left ⊓ right := rfl

/-- SQL `OR` is the shared K3 truth-order disjunction. -/
theorem or_eq_k3_disj (left right : SqlTruth) :
    SqlTruth.or left right = Silmaril.Logic.ManyValued.K3.disj left right := rfl

/-- SQL `OR` is truth-order join. -/
theorem or_eq_sup (left right : SqlTruth) : SqlTruth.or left right = left ⊔ right := rfl

@[simp] theorem not_true : SqlTruth.not SqlTruth.isTrue = SqlTruth.isFalse := by decide
@[simp] theorem not_false : SqlTruth.not SqlTruth.isFalse = SqlTruth.isTrue := by decide
@[simp] theorem not_unknown : SqlTruth.not SqlTruth.isUnknown = SqlTruth.isUnknown := by decide

@[simp] theorem false_and_false : SqlTruth.and SqlTruth.isFalse SqlTruth.isFalse = SqlTruth.isFalse := by decide
@[simp] theorem false_and_unknown : SqlTruth.and SqlTruth.isFalse SqlTruth.isUnknown = SqlTruth.isFalse := by decide
@[simp] theorem false_and_true : SqlTruth.and SqlTruth.isFalse SqlTruth.isTrue = SqlTruth.isFalse := by decide
@[simp] theorem unknown_and_false : SqlTruth.and SqlTruth.isUnknown SqlTruth.isFalse = SqlTruth.isFalse := by decide
@[simp] theorem unknown_and_unknown : SqlTruth.and SqlTruth.isUnknown SqlTruth.isUnknown = SqlTruth.isUnknown := by decide
@[simp] theorem unknown_and_true : SqlTruth.and SqlTruth.isUnknown SqlTruth.isTrue = SqlTruth.isUnknown := by decide
@[simp] theorem true_and_false : SqlTruth.and SqlTruth.isTrue SqlTruth.isFalse = SqlTruth.isFalse := by decide
@[simp] theorem true_and_unknown : SqlTruth.and SqlTruth.isTrue SqlTruth.isUnknown = SqlTruth.isUnknown := by decide
@[simp] theorem true_and_true : SqlTruth.and SqlTruth.isTrue SqlTruth.isTrue = SqlTruth.isTrue := by decide

@[simp] theorem false_or_false : SqlTruth.or SqlTruth.isFalse SqlTruth.isFalse = SqlTruth.isFalse := by decide
@[simp] theorem false_or_unknown : SqlTruth.or SqlTruth.isFalse SqlTruth.isUnknown = SqlTruth.isUnknown := by decide
@[simp] theorem false_or_true : SqlTruth.or SqlTruth.isFalse SqlTruth.isTrue = SqlTruth.isTrue := by decide
@[simp] theorem unknown_or_false : SqlTruth.or SqlTruth.isUnknown SqlTruth.isFalse = SqlTruth.isUnknown := by decide
@[simp] theorem unknown_or_unknown : SqlTruth.or SqlTruth.isUnknown SqlTruth.isUnknown = SqlTruth.isUnknown := by decide
@[simp] theorem unknown_or_true : SqlTruth.or SqlTruth.isUnknown SqlTruth.isTrue = SqlTruth.isTrue := by decide
@[simp] theorem true_or_false : SqlTruth.or SqlTruth.isTrue SqlTruth.isFalse = SqlTruth.isTrue := by decide
@[simp] theorem true_or_unknown : SqlTruth.or SqlTruth.isTrue SqlTruth.isUnknown = SqlTruth.isTrue := by decide
@[simp] theorem true_or_true : SqlTruth.or SqlTruth.isTrue SqlTruth.isTrue = SqlTruth.isTrue := by decide

@[simp] theorem toSqlValue_true : SqlTruth.toSqlValue SqlTruth.isTrue = SqlValue.integer 1 := by decide
@[simp] theorem toSqlValue_false : SqlTruth.toSqlValue SqlTruth.isFalse = SqlValue.integer 0 := by decide
@[simp] theorem toSqlValue_unknown : SqlTruth.toSqlValue SqlTruth.isUnknown = SqlValue.null := by decide

/-- Full SQL `AND` table over `FALSE, UNKNOWN, TRUE` rows and columns. -/
theorem and_truth_table :
    SqlTruth.values.map (fun left => SqlTruth.values.map (fun right => SqlTruth.and left right)) =
      [[SqlTruth.isFalse, SqlTruth.isFalse, SqlTruth.isFalse],
       [SqlTruth.isFalse, SqlTruth.isUnknown, SqlTruth.isUnknown],
       [SqlTruth.isFalse, SqlTruth.isUnknown, SqlTruth.isTrue]] := by decide

/-- Full SQL `OR` table over `FALSE, UNKNOWN, TRUE` rows and columns. -/
theorem or_truth_table :
    SqlTruth.values.map (fun left => SqlTruth.values.map (fun right => SqlTruth.or left right)) =
      [[SqlTruth.isFalse, SqlTruth.isUnknown, SqlTruth.isTrue],
       [SqlTruth.isUnknown, SqlTruth.isUnknown, SqlTruth.isTrue],
       [SqlTruth.isTrue, SqlTruth.isTrue, SqlTruth.isTrue]] := by decide

end SqlTruth

section Observations

@[simp] theorem Full.success_done (answer : Answer) :
    Full.success (.done answer) = some answer := rfl

@[simp] theorem Full.success_reject (reason : String) :
    Full.success (.reject reason) = none := rfl

@[simp] theorem Full.success_error (error : EvalError) :
    Full.success (.error error) = none := rfl

@[simp] theorem Full.success_prefix (labels : List String) (rows : List (List SqlValue)) :
    Full.success (.prefix labels rows) = none := rfl

@[simp] theorem Full.success_abort (reason : String) :
    Full.success (.abort reason) = none := rfl

@[simp] theorem result_success_ok (answer : Answer) :
    Full.success (Result.toFull (.ok answer)) = some answer := rfl

@[simp] theorem result_success_error (error : EvalError) :
    Full.success (Result.toFull (.error error)) = none := rfl

/-- Empty successful rows and a single successful row containing SQL NULL are
different observations. -/
theorem zeroRows_ne_oneNullRow (labels : List String) :
    Answer.ofRows labels [] ≠ Answer.ofRows labels [[SqlValue.null]] := by
  intro h
  have hcard := congrArg (fun rows => match rows with
    | Silmaril.Relational.ResultRows.bag rows => rows.card
    | _ => 0) (congrArg Answer.rows h)
  simp [Answer.ofRows, Answer.rows] at hcard

end Observations

namespace Expr

variable {Ref Ref' : Type}

theorem eval_mapRef (meanings : FunctionMeanings) (lookup : Ref' → SqlValue)
    (f : Ref → Ref') (expr : Expr Ref) :
    (expr.mapRef f).eval meanings lookup = expr.eval meanings (lookup ∘ f) := by
  induction expr with
  | lit value => rfl
  | col ref => rfl
  | eq left right left_ih right_ih => simp [Expr.mapRef, Expr.eval, left_ih, right_ih]
  | not inner ih => simp [Expr.mapRef, Expr.eval, ih]
  | and left right left_ih right_ih => simp [Expr.mapRef, Expr.eval, left_ih, right_ih]
  | or left right left_ih right_ih => simp [Expr.mapRef, Expr.eval, left_ih, right_ih]
  | typeof1 arg ih => simp [Expr.mapRef, Expr.eval, ih]
  | ifnull2 first second first_ih second_ih => simp [Expr.mapRef, Expr.eval, first_ih, second_ih]
  | length1 arg ih => simp [Expr.mapRef, Expr.eval, ih]

end Expr

section Projection

variable {Ref Ref' : Type}

theorem evalProjection_mapRef (meanings : FunctionMeanings) (lookup : Ref' → SqlValue)
    (f : Ref → Ref') (projection : List (Expr Ref)) :
    evalProjection meanings lookup (projection.map (Expr.mapRef f)) =
      evalProjection meanings (lookup ∘ f) projection := by
  induction projection with
  | nil => rfl
  | cons head tail ih => simp [evalProjection, Expr.eval_mapRef, ih]

end Projection

section Lookup

variable {width leftWidth rightWidth : Nat}

theorem lookupQualified_ref1N (row : List SqlValue) (col : Fin width) :
    lookupQualified [row] [width] (ref1N col) = lookupSingle row col := by
  simp [lookupQualified, lookupSingle, ref1N]

theorem lookupQualified_ref2N_left (leftRow rightRow : List SqlValue) (col : Fin leftWidth) :
    lookupQualified [leftRow, rightRow] [leftWidth, rightWidth] (ref2N (.inl col)) =
      lookupTwo (leftWidth := leftWidth) (rightWidth := rightWidth) leftRow rightRow (.inl col) := by
  simp [lookupQualified, lookupTwo, ref2N]

theorem lookupQualified_ref2N_right (leftRow rightRow : List SqlValue) (col : Fin rightWidth) :
    lookupQualified [leftRow, rightRow] [leftWidth, rightWidth] (ref2N (.inr col)) =
      lookupTwo (leftWidth := leftWidth) (rightWidth := rightWidth) leftRow rightRow (.inr col) := by
  simp [lookupQualified, lookupTwo, ref2N]

theorem lookupQualified_ref2N (leftRow rightRow : List SqlValue) :
    lookupQualified [leftRow, rightRow] [leftWidth, rightWidth] ∘ ref2N =
      lookupTwo (leftWidth := leftWidth) (rightWidth := rightWidth) leftRow rightRow := by
  funext ref
  cases ref with
  | inl col => exact lookupQualified_ref2N_left leftRow rightRow col
  | inr col => exact lookupQualified_ref2N_right leftRow rightRow col

end Lookup

section EvalEnvs

variable {Ref Ref' : Type}

theorem evalEnvs_mapRef (meanings : FunctionMeanings)
    (projection : List (Expr Ref)) (predicate : Expr Ref) (f : Ref → Ref')
    (lookups : List (Ref' → SqlValue)) :
    evalEnvs meanings (projection.map (Expr.mapRef f)) (predicate.mapRef f) lookups =
      evalEnvs meanings projection predicate (lookups.map fun lookup => lookup ∘ f) := by
  induction lookups with
  | nil => rfl
  | cons lookup rest ih =>
      simp [evalEnvs, Expr.eval_mapRef meanings lookup f predicate,
        evalProjection_mapRef meanings lookup f projection, ih]

end EvalEnvs

section Diagrams

/-- **Single-table commuting diagram.** The direct one-table evaluator and the
general footprint evaluator agree after `lift1N`, for any stable scalar
meanings. -/
theorem eval_lift1N {width : Nat} (meanings : FunctionMeanings)
    (q : Select1 width) (table : List (List SqlValue)) :
    evalSelectN meanings (lift1N q) (table.map fun row => [row]) =
      evalSelect1 meanings q table := by
  unfold evalSelectN evalSelect1 lift1N
  simp only [List.map_map]
  rw [evalEnvs_mapRef]
  have hlookups :
      List.map (fun lookup => lookup ∘ ref1N)
          (List.map (((fun productRow => lookupQualified productRow [width]) ∘ fun row => [row])) table) =
        List.map (fun row => lookupSingle row) table := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro row _
    funext col
    exact lookupQualified_ref1N row col
  rw [hlookups]

/-- **Two-table commuting diagram.** The direct two-table evaluator and the
general footprint evaluator agree after `lift2N` and the two-table product
footprint. Duplicate rows are retained by the bag answer; this theorem makes no
order guarantee. -/
theorem eval_lift2N {leftWidth rightWidth : Nat} (meanings : FunctionMeanings)
    (q : Select2 leftWidth rightWidth) (left right : List (List SqlValue)) :
    evalSelectN meanings (lift2N q) (productRows2 left right) =
      evalSelect2 meanings q left right := by
  unfold evalSelectN evalSelect2 lift2N productRows2
  simp only [List.map_map]
  rw [evalEnvs_mapRef]
  have hlookups :
      List.map (fun lookup => lookup ∘ ref2N)
          (List.map (((fun productRow => lookupQualified productRow [leftWidth, rightWidth]) ∘
            fun pair => [pair.1, pair.2])) (left.product right)) =
        List.map (fun pair => lookupTwo pair.1 pair.2) (left.product right) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro pair _
    funext ref
    exact congrFun (lookupQualified_ref2N (leftWidth := leftWidth) (rightWidth := rightWidth)
      pair.1 pair.2) ref
  rw [hlookups]

end Diagrams

end Silmaril.SQLite.Relational.SelectWhere
