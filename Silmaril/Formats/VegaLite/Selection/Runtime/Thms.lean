module

import Silmaril.Formats.VegaLite.Selection.Runtime.Defs

/-! # Selection runtime: properties and checked examples

Structural theorems about the selection runtime semantics, including:
- Store operation lemmas
- State emptiness properties
- Evaluation determinacy for parameter predicates
- Empty-policy interaction
- Predicate algebra properties
- Task-namespaced open goals for step function
- Checked example transitions with concrete data

## Checked examples

The examples use `String` fields and `Unit` as a trivial `Temporal`
type (no datetime values needed for structural semantics checks).
Each example constructs a concrete trace and checks the resulting
store state and predicate outcomes by `simp`.

## Direct elaboration

All predicates and conditions evaluated in the examples come directly
from `VegaLite.Condition.Defs` (`ConditionTest`, `PredicateComp`,
`ParameterPredicate`), not from parallel types.
-/

namespace Silmaril.Formats.VegaLite.Selection.Runtime

open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Data
open Silmaril.Formats.VegaLite.Selection
open Silmaril.Formats.VegaLite.Condition

/-! ## Store operation properties -/

variable {F Temporal : Type} in
/-- The `.empty` state is empty. -/
theorem SelectionState.empty_isEmpty :
    (SelectionState.empty : SelectionState F Temporal).isEmpty = true := rfl

variable {F Temporal : Type} in
/-- A points state with no tuples is empty. -/
theorem SelectionState.points_nil_isEmpty :
    (SelectionState.points (F := F) (Temporal := Temporal) []).isEmpty = true := rfl

variable {F Temporal : Type} in
/-- A points state with at least one tuple is not empty. -/
theorem SelectionState.points_cons_not_isEmpty (t : SelectionTuple F Temporal)
    (ts : List (SelectionTuple F Temporal)) :
    (SelectionState.points (t :: ts)).isEmpty = false := rfl

variable {F Temporal : Type} in
/-- Looking up a missing name in an empty store yields `.empty`. -/
theorem lookup_empty_store (name : String) :
    SelectionStore.lookup ([] : SelectionStore F Temporal) name =
    SelectionState.empty := by
  simp [SelectionStore.lookup]

variable {F Temporal : Type} in
/-- Updating an empty store adds the entry. -/
theorem update_empty_store (name : String) (state : SelectionState F Temporal) :
    SelectionStore.update ([] : SelectionStore F Temporal) name state =
    [(name, state)] := by
  simp [SelectionStore.update]

/-! ## Evaluation determinacy -/

variable {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal] in
/-- `evalConditionTest` on a `.param` condition always returns `some`. -/
theorem evalConditionTest_param_isSome
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (name : String) (empty : Bool) :
    (evalConditionTest store datum (.param name empty)).isSome = true := by
  simp [evalConditionTest]

variable {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal] in
/-- A pure selection-predicate leaf always returns `some`. -/
theorem evalPredicateLeaf_selection_isSome
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (pp : ParameterPredicate) :
    (evalPredicateLeaf store datum (.selection pp)).isSome = true := by
  simp [evalPredicateLeaf]

/-! ## Empty-policy interaction -/

variable {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal] in
/-- A parameter predicate with `empty = true` on the empty store passes. -/
theorem evalParameterPredicate_empty_store_true
    (datum : SelectionTuple F Temporal) (name : String) :
    evalParameterPredicate ([] : SelectionStore F Temporal) datum
      { param := name, empty := true } = true := by
  simp [evalParameterPredicate, SelectionStore.lookup, SelectionState.isEmpty]

variable {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal] in
/-- A parameter predicate with `empty = false` on the empty store fails. -/
theorem evalParameterPredicate_empty_store_false
    (datum : SelectionTuple F Temporal) (name : String) :
    evalParameterPredicate ([] : SelectionStore F Temporal) datum
      { param := name, empty := false } = false := by
  simp [evalParameterPredicate, SelectionStore.lookup, SelectionState.isEmpty]

variable {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal] in
/-- `evalConditionTest` with `.param` on empty store, `empty = true` → passes. -/
theorem evalConditionTest_param_empty_store_true
    (datum : SelectionTuple F Temporal) (name : String) :
    evalConditionTest ([] : SelectionStore F Temporal) datum
      (.param name true) = some true := by
  simp [evalConditionTest, evalParameterPredicate, SelectionStore.lookup,
        SelectionState.isEmpty]

variable {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal] in
/-- `evalConditionTest` with `.param` on empty store, `empty = false` → fails. -/
theorem evalConditionTest_param_empty_store_false
    (datum : SelectionTuple F Temporal) (name : String) :
    evalConditionTest ([] : SelectionStore F Temporal) datum
      (.param name false) = some false := by
  simp [evalConditionTest, evalParameterPredicate, SelectionStore.lookup,
        SelectionState.isEmpty]

/-! ## Predicate algebra properties -/

variable {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal] in
/-- Double negation in evaluation: `not (not leaf)` ≡ `leaf` for
selection-predicate leaves. -/
theorem evalPredicateComp_not_not_selection
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (pp : ParameterPredicate) :
    evalPredicateComp store datum
      (.not (.not (.leaf (.selection pp)))) =
    evalPredicateComp store datum
      (.leaf (.selection pp)) := by
  simp [evalPredicateComp, evalPredicateLeaf, Option.map, Bool.not_not]

/-! ## Point matching properties -/

variable {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)] in
/-- An empty tuple list matches no datum. -/
theorem matchesAnyTuple_nil (datum : SelectionTuple F Temporal) :
    matchesAnyTuple datum [] = false := by
  simp [matchesAnyTuple]

variable {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)] in
/-- An empty stored tuple matches any datum (vacuously). -/
theorem tupleMatches_nil (datum : SelectionTuple F Temporal) :
    tupleMatches datum [] = true := by
  simp [tupleMatches]

/-! ## Step function properties (open goals)

These properties require list-operation lemmas that are straightforward
but verbose.  They are stated here as `Task` goals per branch policy. -/

namespace Task

variable {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)]

/-- Clearing a selection twice is the same as clearing once. -/
def step_clear_idempotent : Prop :=
  ∀ (store : SelectionStore F Temporal) (name : String),
    step (step store (.clear name)) (.clear name) =
    step store (.clear name)

/-- After a clear, the named selection is empty. -/
def step_clear_isEmpty : Prop :=
  ∀ (store : SelectionStore F Temporal) (name : String),
    SelectionStore.lookup (step store (.clear name)) name = .empty

/-- A single indicate replaces whatever was there before. -/
def step_indicate_singleton : Prop :=
  ∀ (store : SelectionStore F Temporal) (name : String)
    (tuple : SelectionTuple F Temporal),
    SelectionStore.lookup (step store (.indicate name tuple)) name =
    .points [tuple]

/-- A brush with non-empty bounds replaces the interval state. -/
def step_brush_replaces : Prop :=
  ∀ (store : SelectionStore F Temporal) (name : String)
    (bounds : List (IntervalBound F Temporal)),
    bounds ≠ [] →
    SelectionStore.lookup (step store (.brush name bounds)) name =
    .intervals bounds

end Task

/-- Clear idempotency holds conditionally on `Task.step_clear_idempotent`. -/
theorem step_clear_idempotent_of
    {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)]
    (h : @Task.step_clear_idempotent F Temporal _ _)
    (store : SelectionStore F Temporal) (name : String) :
    step (step store (.clear name)) (.clear name) =
    step store (.clear name) :=
  h store name

/-! ## Checked example transitions

These examples verify concrete selection scenarios end-to-end:
trace execution, store state inspection, predicate evaluation, and
conditional encoding — all using the rich AST types from the
integration branch.

They use `String` fields and `Unit` as the trivial `Temporal` type. -/

/-- Trivial `CellValueOrd` for `Unit` temporal (no temporal values used). -/
instance : CellValueOrd Unit where
  compare a b :=
    match a, b with
    | .number d1, .number d2 =>
      if d1.negative == d2.negative && d1.coefficient == d2.coefficient &&
         d1.exponent == d2.exponent
      then .eq
      else if d1.negative && !d2.negative then .lt
      else if !d1.negative && d2.negative then .gt
      else .incomparable
    | .string s1, .string s2 =>
      if s1 == s2 then .eq
      else if s1 < s2 then .lt
      else .gt
    | .bool b1, .bool b2 =>
      if b1 == b2 then .eq
      else if !b1 && b2 then .lt
      else .gt
    | _, _ => .incomparable

/-- Helper: construct a string cell value. -/
private def sv (s : String) : CellValue Unit := .string s

/-- Helper: construct a numeric cell value from a natural number. -/
private def nv (n : Nat) : CellValue Unit :=
  .number { negative := false, coefficient := n, exponent := 0 }

/-! ### Example 1: Point selection — indicate then clear -/

/-- After indicating, then clearing, the store is empty for that selection. -/
theorem example_indicate_clear :
    let trace : Trace String Unit := [
      .indicate "sel1" [("Origin", sv "USA")],
      .clear "sel1"
    ]
    SelectionStore.lookup (runTraceEmpty trace) "sel1" = .empty := by
  simp [runTraceEmpty, runTrace, step, SelectionStore.update,
        SelectionStore.lookup, sv]

/-! ### Example 2: Toggle behavior -/

/-- Toggle adds a point, then removes it on second toggle. -/
theorem example_toggle :
    let trace : Trace String Unit := [
      .toggle "sel1" [("Origin", sv "USA")],
      .toggle "sel1" [("Origin", sv "Europe")],
      .toggle "sel1" [("Origin", sv "USA")]
    ]
    SelectionStore.lookup (runTraceEmpty trace) "sel1" =
      .points [[("Origin", sv "Europe")]] := by
  simp [runTraceEmpty, runTrace, step, SelectionStore.update,
        SelectionStore.lookup, sv, hasTuple, tupleMatches,
        removeTuple]

/-! ### Example 3: Interval selection — brush -/

/-- A brush sets interval bounds. -/
theorem example_brush :
    let trace : Trace String Unit := [
      .brush "sel2" [⟨"Horsepower", nv 50, nv 150⟩]
    ]
    SelectionStore.lookup (runTraceEmpty trace) "sel2" =
      .intervals [⟨"Horsepower", nv 50, nv 150⟩] := by
  simp [runTraceEmpty, runTrace, step, SelectionStore.update,
        SelectionStore.lookup, nv]

/-! ### Example 4: Parameter predicate evaluation (matching datum)

Uses `ConditionTest.param` from `Condition.Defs` — directly
elaborating the integration branch's AST. -/

/-- A matching datum passes the parameter predicate. -/
theorem example_predicate_match :
    let store : SelectionStore String Unit :=
      [("sel1", .points [[("Origin", sv "USA")]])]
    let datum := [("Origin", sv "USA")]
    evalConditionTest store datum (.param "sel1" true) = some true := by
  simp [evalConditionTest, evalParameterPredicate, SelectionStore.lookup,
        SelectionState.isEmpty, matchesState, matchesAnyTuple,
        tupleMatches, sv]

/-- A non-matching datum fails the parameter predicate. -/
theorem example_predicate_no_match :
    let store : SelectionStore String Unit :=
      [("sel1", .points [[("Origin", sv "USA")]])]
    let datum := [("Origin", sv "Europe")]
    evalConditionTest store datum (.param "sel1" true) = some false := by
  simp [evalConditionTest, evalParameterPredicate, SelectionStore.lookup,
        SelectionState.isEmpty, matchesState, matchesAnyTuple,
        tupleMatches, sv]

/-! ### Example 5: Compound predicate (AND via PredicateComp)

Uses `PredicateComp.and` with selection-predicate leaves from
`Condition.Defs`. -/

/-- AND of two matching selection predicates passes. -/
theorem example_and_predicate :
    let store : SelectionStore String Unit :=
      [("sel1", .points [[("Origin", sv "USA")]]),
       ("sel2", .points [[("Cylinders", nv 4)]])]
    let datum := [("Origin", sv "USA"), ("Cylinders", nv 4)]
    let pred : PredicateComp String Unit := .and [
      .leaf (.selection { param := "sel1", empty := true }),
      .leaf (.selection { param := "sel2", empty := true })
    ]
    evalPredicateComp store datum pred = some true := by
  simp [evalPredicateComp, evalPredicateComp.go, evalPredicateLeaf,
        evalParameterPredicate, SelectionStore.lookup, SelectionState.isEmpty,
        matchesState, matchesAnyTuple, tupleMatches, sv, nv, kleeneAnd]

/-! ### Example 6: Empty policy interaction via ConditionTest -/

/-- AND(empty=true, empty=false) on empty store: `some false`
(the `empty=false` parameter dominates). -/
theorem example_empty_policy_and :
    let store : SelectionStore String Unit := []
    let datum : SelectionTuple String Unit := [("x", nv 1)]
    let pred : PredicateComp String Unit := .and [
      .leaf (.selection { param := "sel1", empty := true }),
      .leaf (.selection { param := "sel2", empty := false })
    ]
    evalPredicateComp store datum pred = some false := by
  simp [evalPredicateComp, evalPredicateComp.go, evalPredicateLeaf,
        evalParameterPredicate, SelectionStore.lookup, SelectionState.isEmpty,
        kleeneAnd]

/-! ### Example 7: Conditional encoding evaluation

Uses `ConditionalValue` and `RichChannelDef` from `Condition.Defs`,
demonstrating the full condition → channel-result pipeline. -/

/-- When a selection is active and matches, the conditional value applies. -/
theorem example_conditional_value :
    let store : SelectionStore String Unit :=
      [("sel1", .points [[("Origin", sv "USA")]])]
    let datum := [("Origin", sv "USA")]
    let cv : ConditionalValue String Unit :=
      { condition := .param "sel1" true
        value := some (.string (Json.stringUnits "red")) }
    evalConditionalValue store datum cv = some true := by
  simp [evalConditionalValue, evalConditionTest, evalParameterPredicate,
        SelectionStore.lookup, SelectionState.isEmpty, matchesState,
        matchesAnyTuple, tupleMatches, sv]

/-- When a selection does not match, the base channel applies. -/
theorem example_conditional_fallback :
    let store : SelectionStore String Unit :=
      [("sel1", .points [[("Origin", sv "USA")]])]
    let datum := [("Origin", sv "Europe")]
    let rch : RichChannelDef String Unit :=
      { base := { field := some "Origin", type := some .nominal }
        condition := some
          { condition := .param "sel1" true
            value := some (.string (Json.stringUnits "red")) } }
    evalRichChannelDef store datum rch =
      .channel { field := some "Origin", type := some .nominal } := by rfl

/-! ### Example 8: Multi-view resolution -/

/-- Union of two point selections merges tuples. -/
theorem example_resolve_union :
    resolveMultiView (F := String) (Temporal := Unit) .union
      [.points [[("x", nv 1)]], .points [[("x", nv 2)]]] =
      .points [[("x", nv 1)], [("x", nv 2)]] := by
  simp [resolveMultiView, nv]

/-- Global resolution takes the first view's state. -/
theorem example_resolve_global :
    resolveMultiView (F := String) (Temporal := Unit) .global
      [.points [[("x", nv 1)]], .points [[("x", nv 2)]]] =
      .points [[("x", nv 1)]] := by
  simp [resolveMultiView]

end Silmaril.Formats.VegaLite.Selection.Runtime
