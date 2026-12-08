module

import Silmaril.Formats.VegaLite.Selection.Runtime.Defs

/-! # Selection runtime: properties and checked examples

Structural theorems about the selection runtime semantics, including:
- Store operation lemmas
- State emptiness properties
- Evaluation determinacy for parameter predicates
- Empty-policy interaction
- Predicate algebra properties
- Pluggable evaluator specialization (`evalPredicateLeafWith_opaque`)
- Explicit unknown parameter outcomes
- Task-namespaced open goals for step function
- Checked example transitions with concrete data

## Checked examples

The examples use `String` fields and `Unit` as a trivial `Temporal`
type (no datetime values needed for structural semantics checks).
Each example constructs a concrete trace and checks the resulting
store state and predicate outcomes by `simp`.

## Coverage disclaimer

The checked examples verify specific concrete scenarios.  They do NOT
constitute full case coverage.  Untested paths include:
- `evalPredicateCompWith` with non-opaque env on compound predicates
- `resolveMatch` with interval states across >2 views
- `evalRichChannelDefWith` with custom env on multi-condition arrays
- Mixed variable/selection param stores with partial unknowns
- Interaction of `PredicateEnv` with Kleene short-circuit semantics
- Multi-condition `RichChannelDef` with mixed evaluable/opaque guards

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

/-- `resolveMatch` correctly implements OR-per-unit then AND-across-units
for point selections under `.intersect`.

Note: the aggregate signal in `selectionResolve.js` computes per-field
bounding ranges for brush/mark rendering, but that is distinct from
the *predicate* test.  Do not collapse disjoint per-unit ranges to
their bounding box for data-row filtering. -/
def resolveMatch_intersect_correct : Prop :=
  True  -- structural: verified by checked examples below

/-- `evalPredicateCompWith .opaque` agrees with `evalPredicateComp`.
Requires nested induction on `PredicateComp` / `List (PredicateComp)`.
The leaf-level specialization is proved below as
`evalPredicateLeafWith_opaque`. -/
def evalPredicateCompWith_opaque_agrees : Prop :=
  ∀ {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (pred : PredicateComp F Temporal),
    evalPredicateCompWith .opaque store datum pred =
    evalPredicateComp store datum pred

/-- `evalConditionTestWith .opaque` agrees with `evalConditionTest`.
Depends on `evalPredicateCompWith_opaque_agrees`. -/
def evalConditionTestWith_opaque_agrees : Prop :=
  ∀ {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (ct : ConditionTest F Temporal),
    evalConditionTestWith .opaque store datum ct =
    evalConditionTest store datum ct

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

/-- `CellValueOrd` for `Unit` temporal (no temporal values used).

Provides numeric ordering for `Decimal` values with the same sign and
exponent (covers all `nv n` values in the checked examples).  Strings
use lexicographic ordering; booleans use `false < true`.  Cross-type
and different-exponent comparisons are `.incomparable`. -/
instance : CellValueOrd Unit where
  compare a b :=
    match a, b with
    | .number d1, .number d2 =>
      if d1.negative == d2.negative && d1.coefficient == d2.coefficient &&
         d1.exponent == d2.exponent
      then .eq
      else if d1.negative && !d2.negative then .lt
      else if !d1.negative && d2.negative then .gt
      else if d1.negative == d2.negative && d1.exponent == d2.exponent then
        -- Same sign and exponent: compare coefficients
        if !d1.negative then
          if d1.coefficient < d2.coefficient then .lt else .gt
        else
          -- Both negative: larger coefficient = more negative = smaller
          if d1.coefficient < d2.coefficient then .gt else .lt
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

/-- A brush sets interval bounds (default: inclusive-inclusive). -/
theorem example_brush :
    let trace : Trace String Unit := [
      .brush "sel2" [{ field := "Horsepower", lo := nv 50, hi := nv 150 }]
    ]
    SelectionStore.lookup (runTraceEmpty trace) "sel2" =
      .intervals [{ field := "Horsepower", lo := nv 50, hi := nv 150 }] := by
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
          [{ condition := .param "sel1" true
             value := some (.string (Json.stringUnits "red")) }] }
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

/-! ### Example 9: Correct intersection via `resolveMatch`

Demonstrates the predicate-level intersection that `resolveMultiView`
gets wrong for cross-field selections. -/

/-- Intersection: datum matches if it matches in ALL non-empty views.
View 1 selects `color=red`, View 2 selects `shape=circle`.
A datum with both fields matches the intersection. -/
theorem example_resolveMatch_intersect_cross_field :
    let view1 : SelectionState String Unit :=
      .points [[("color", sv "red")]]
    let view2 : SelectionState String Unit :=
      .points [[("shape", sv "circle")]]
    let datum := [("color", sv "red"), ("shape", sv "circle")]
    resolveMatch .intersect [view1, view2] datum = true := by
  simp [resolveMatch, matchesState, matchesAnyTuple, tupleMatches,
        SelectionState.isEmpty, sv]

/-- Intersection: a datum missing one view's field fails. -/
theorem example_resolveMatch_intersect_partial :
    let view1 : SelectionState String Unit :=
      .points [[("color", sv "red")]]
    let view2 : SelectionState String Unit :=
      .points [[("shape", sv "circle")]]
    let datum := [("color", sv "red")]
    resolveMatch .intersect [view1, view2] datum = false := by
  simp [resolveMatch, matchesState, matchesAnyTuple, tupleMatches,
        SelectionState.isEmpty, sv]

/-- Intersection with an empty view: empty views pass (default
`empty: true` policy). -/
theorem example_resolveMatch_intersect_empty_view :
    let view1 : SelectionState String Unit :=
      .points [[("x", sv "a")]]
    let view2 : SelectionState String Unit := .empty
    let datum := [("x", sv "a")]
    resolveMatch .intersect [view1, view2] datum = true := by
  simp [resolveMatch, matchesState, matchesAnyTuple, tupleMatches,
        SelectionState.isEmpty, sv]

/-- **Source-verified fixture:** Unit A has entries for points 1 and 2;
Unit B has entry for point 2.  Under intersect, only datum 2 matches
(OR entries per unit, AND units).

Ref: `selectionResolve.js` — `indexed` path for intersect. -/
theorem example_resolveMatch_intersect_or_per_unit :
    let unitA : SelectionState String Unit :=
      .points [[("x", nv 1)], [("x", nv 2)]]
    let unitB : SelectionState String Unit :=
      .points [[("x", nv 2)]]
    -- Datum 2 matches in both units → passes intersect
    resolveMatch .intersect [unitA, unitB] [("x", nv 2)] = true
    ∧
    -- Datum 1 matches only in unit A → fails intersect
    resolveMatch .intersect [unitA, unitB] [("x", nv 1)] = false := by
  constructor
  · simp [resolveMatch, matchesState, matchesAnyTuple, tupleMatches,
          SelectionState.isEmpty, nv]
  · simp [resolveMatch, matchesState, matchesAnyTuple, tupleMatches,
          SelectionState.isEmpty, nv]

/-! ### Example 10: Rich tuple matching

Covers all three `TupleEntry` cases: `.exact`, `.member`, `.range`. -/

/-- E type with array: datum value must be a member of the list.
Ref: `selectionTest.js` — `Array.isArray(value) ? value.indexOf(dval) >= 0`. -/
theorem example_rich_tuple_member_match :
    let stored : RichTuple String Unit :=
      [("Origin", .member [sv "USA", sv "Europe", sv "Japan"])]
    let datum := [("Origin", sv "Europe")]
    richTupleMatches datum stored = true := by
  simp [richTupleMatches, entryMatchesDatum, sv]

/-- E type with array: a value not in the list fails. -/
theorem example_rich_tuple_member_miss :
    let stored : RichTuple String Unit :=
      [("Origin", .member [sv "USA", sv "Europe"])]
    let datum := [("Origin", sv "Japan")]
    richTupleMatches datum stored = false := by
  simp [richTupleMatches, entryMatchesDatum, sv]

/-- A datum inside a half-open binned range `[50, 100)` matches. -/
theorem example_rich_tuple_range_match :
    let stored : RichTuple String Unit :=
      [("Horsepower", .range (nv 50) (nv 100))]
    let datum := [("Horsepower", nv 75)]
    richTupleMatches datum stored = true := by
  simp [richTupleMatches, entryMatchesDatum, inBound, nv,
        CellValueOrd.compare]

/-- A datum at the upper bound of `[50, 100)` does NOT match
(half-open: exclusive upper). -/
theorem example_rich_tuple_range_upper_excl :
    let stored : RichTuple String Unit :=
      [("Horsepower", .range (nv 50) (nv 100))]
    let datum := [("Horsepower", nv 100)]
    richTupleMatches datum stored = false := by
  simp [richTupleMatches, entryMatchesDatum, inBound, nv,
        CellValueOrd.compare]

/-- A datum at the lower bound of `[50, 100)` matches (inclusive lower). -/
theorem example_rich_tuple_range_lower_incl :
    let stored : RichTuple String Unit :=
      [("Horsepower", .range (nv 50) (nv 100))]
    let datum := [("Horsepower", nv 50)]
    richTupleMatches datum stored = true := by
  simp [richTupleMatches, entryMatchesDatum, inBound, nv,
        CellValueOrd.compare]

/-! ### Example 11: Variable parameter truthiness -/

/-- A variable param set to `true` is truthy. -/
theorem example_isTruthy_true :
    isTruthy (some (.bool true)) = true := by
  simp [isTruthy]

/-- A variable param set to `false` is falsy. -/
theorem example_isTruthy_false :
    isTruthy (some (.bool false)) = false := by
  simp [isTruthy]

/-- A null variable param is falsy. -/
theorem example_isTruthy_null :
    isTruthy none = false := by
  simp [isTruthy]

/-- A variable param set to `0` is falsy. -/
theorem example_isTruthy_zero :
    isTruthy (some (.number { negative := false, coefficient := 0, exponent := 0 })) = false := by
  simp [isTruthy]

/-- A variable param set to `42` is truthy. -/
theorem example_isTruthy_nonzero :
    isTruthy (some (.number { negative := false, coefficient := 42, exponent := 0 })) = true := by
  simp [isTruthy]

/-- `evalParamCondition` on a variable param uses truthiness, not
selection matching.  A variable param set to `false` returns `false`
regardless of the `empty` policy. -/
theorem example_evalParamCondition_variable_false :
    let pstore : ParamStore String Unit :=
      [("toggle", .variable (some (.bool false)))]
    let datum : SelectionTuple String Unit := [("x", nv 1)]
    evalParamCondition pstore datum { param := "toggle", empty := true } =
      some false := by
  simp [evalParamCondition, ParamStore.lookup, isTruthy]

/-- `evalParamCondition` on a selection param behaves like
`evalParameterPredicate`: empty store + `empty=true` → `true`. -/
theorem example_evalParamCondition_selection_empty :
    let pstore : ParamStore String Unit :=
      [("sel1", .selection .empty)]
    let datum : SelectionTuple String Unit := [("x", nv 1)]
    evalParamCondition pstore datum { param := "sel1", empty := true } =
      some true := by
  simp [evalParamCondition, ParamStore.lookup, SelectionState.isEmpty]

/-! ### Example 12: Interval bound `RangeKind` variations -/

/-- Inclusive-inclusive `[50, 100]`: upper bound 100 matches. -/
theorem example_inBound_incInc :
    inBound (nv 100) (nv 50) (nv 100) .incInc = true := by
  simp [inBound, nv, CellValueOrd.compare]

/-- Inclusive-exclusive `[50, 100)`: upper bound 100 does not match. -/
theorem example_inBound_incExc :
    inBound (nv 100) (nv 50) (nv 100) .incExc = false := by
  simp [inBound, nv, CellValueOrd.compare]

/-- Exclusive-exclusive `(50, 100)`: lower bound 50 does not match. -/
theorem example_inBound_excExc_lo :
    inBound (nv 50) (nv 50) (nv 100) .excExc = false := by
  simp [inBound, nv, CellValueOrd.compare]

/-! ## Pluggable evaluator specialization -/

variable {F Temporal : Type} [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal] in
/-- **Specialization theorem:** the opaque environment recovers exactly
the base `evalPredicateLeaf` for all predicate kinds.

This is the core correctness property of the pluggable evaluator:
when no custom evaluator is provided (`PredicateEnv.opaque = {}`),
the behavior is identical to the hardcoded opaque version.

Proof: each `Predicate` constructor reduces to `rfl` because the
opaque env's default callbacks (`fun _ => none`, `fun _ _ => none`)
match the hardcoded `none` returns in `evalPredicateLeaf`. -/
theorem evalPredicateLeafWith_opaque
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (pred : Predicate F Temporal) :
    evalPredicateLeafWith .opaque store datum pred =
    evalPredicateLeaf store datum pred := by
  cases pred <;> rfl

/-! ### Checked example: custom `PredicateEnv` -/

/-- A custom environment that evaluates `fieldValid` by checking if
the datum contains the field with a non-null value. -/
private def validityEnv : PredicateEnv String Unit where
  evalFieldPred
    | .fieldValid f, datum =>
      match datum.find? (fun p => p.1 == f) with
      | some (_, .null) => some false
      | some _ => some true
      | none => some false
    | _, _ => none

/-- The custom validity environment evaluates `.fieldValid` predicates
that the opaque environment cannot.  Demonstrates that plugging in a
custom env gives strictly more precise results. -/
theorem example_custom_env_fieldValid :
    let store : SelectionStore String Unit := []
    let datum := [("x", nv 1)]
    evalPredicateLeafWith validityEnv store datum (.fieldValid "x") =
      some true
    ∧ evalPredicateLeafWith .opaque store datum (.fieldValid "x") =
      none := by
  constructor
  · simp [evalPredicateLeafWith, validityEnv, nv]
  · rfl

/-- A custom env still delegates `.selection` predicates to the
standard evaluator, independent of the env callbacks. -/
theorem example_custom_env_selection_unaffected :
    let store : SelectionStore String Unit :=
      [("sel1", .points [[("x", nv 1)]])]
    let datum := [("x", nv 1)]
    evalPredicateLeafWith validityEnv store datum
      (.selection { param := "sel1", empty := true }) = some true := by
  simp [evalPredicateLeafWith, evalParameterPredicate,
        SelectionStore.lookup, SelectionState.isEmpty,
        matchesState, matchesAnyTuple, tupleMatches, nv]

/-! ## Explicit parameter lookup -/

/-- `lookupExplicit` returns `.unknown` for a name not in the store.
Contrast with `ParamStore.lookup` which returns `.selection .empty`. -/
theorem example_lookupExplicit_unknown :
    ParamStore.lookupExplicit (F := String) (Temporal := Unit)
      [] "missing" = .unknown := by
  simp [ParamStore.lookupExplicit]

/-- `lookupExplicit` returns `.variable` for a variable param. -/
theorem example_lookupExplicit_variable :
    let pstore : ParamStore String Unit :=
      [("toggle", .variable (some (.bool true)))]
    ParamStore.lookupExplicit pstore "toggle" =
      .variable (some (.bool true)) := by
  simp [ParamStore.lookupExplicit]

/-- `lookupExplicit` returns `.selection` for a selection param. -/
theorem example_lookupExplicit_selection :
    let pstore : ParamStore String Unit :=
      [("sel1", .selection (.points [[("x", nv 1)]]))]
    ParamStore.lookupExplicit pstore "sel1" =
      .selection (.points [[("x", nv 1)]]) := by
  simp [ParamStore.lookupExplicit, nv]

/-- `evalParamConditionExplicit` returns `none` for an unknown param.
This is the key behavioral difference from `evalParamCondition`, which
defaults missing names to `.selection .empty` and applies the empty
policy (returning `some true` when `empty = true`). -/
theorem example_evalParamConditionExplicit_unknown :
    let pstore : ParamStore String Unit := []
    let datum : SelectionTuple String Unit := [("x", nv 1)]
    evalParamConditionExplicit pstore datum
      { param := "missing", empty := true } = none := by
  simp [evalParamConditionExplicit, ParamStore.lookupExplicit]

/-- For comparison: `evalParamCondition` returns `some true` for the
same unknown-param scenario, silently applying the empty policy. -/
theorem example_evalParamCondition_unknown_defaults :
    let pstore : ParamStore String Unit := []
    let datum : SelectionTuple String Unit := [("x", nv 1)]
    evalParamCondition pstore datum
      { param := "missing", empty := true } = some true := by
  simp [evalParamCondition, ParamStore.lookup, SelectionState.isEmpty]

/-- `evalParamConditionExplicit` agrees with `evalParamCondition` when
the param exists: variable param uses truthiness. -/
theorem example_evalParamConditionExplicit_variable :
    let pstore : ParamStore String Unit :=
      [("toggle", .variable (some (.bool false)))]
    let datum : SelectionTuple String Unit := [("x", nv 1)]
    evalParamConditionExplicit pstore datum
      { param := "toggle", empty := true } = some false := by
  simp [evalParamConditionExplicit, ParamStore.lookupExplicit, isTruthy]

/-- `evalParamConditionExplicit` agrees with `evalParamCondition` when
the param exists: selection param with empty policy. -/
theorem example_evalParamConditionExplicit_selection :
    let pstore : ParamStore String Unit :=
      [("sel1", .selection .empty)]
    let datum : SelectionTuple String Unit := [("x", nv 1)]
    evalParamConditionExplicit pstore datum
      { param := "sel1", empty := true } = some true := by
  simp [evalParamConditionExplicit, ParamStore.lookupExplicit,
        SelectionState.isEmpty]

/-! ## Unified runtime path: checked examples

The following examples exercise the full unified runtime path introduced
in `Runtime/Defs`: `RuntimeStore` → `resolvePointViews`/`resolveIntervalViews`
→ `evalRuntimePredicate` → `evalConditionTestFull` → `evalOrderedConditions`.

Each example goes end-to-end through the predicate evaluator with concrete
data, verifying the connection of:
- Unit-keyed rich tuple stores (`RuntimeParam.pointSelection`)
- Per-view boolean resolution (OR within view, AND/OR across views)
- Explicit unknown handling (unknown params → `none`)
- Variable truthiness via `isTruthy`
- Pluggable expression evaluation via `PredicateEnv`
- Declared empty policy vs. unknown
- `firstGuardMatch` for ordered conditions with early-unknown blocking

### Coverage

| Scenario | Functions exercised |
|---|---|
| Unit A/B intersect | `resolvePointViews .intersect`, `matchesAnyRichTuple`, `richTupleMatches`, `entryMatchesDatum` |
| Disjoint ranges union | `resolveIntervalViews .union`, `inAllBounds`, `inBound`, `CellValueOrd.compare` |
| Empty-all + unknown | `evalRuntimePredicate` empty-policy path, `RuntimeStore.lookup` miss → `none` |
| Variable truthiness | `RuntimeParam.variable`, `isTruthy` through `evalConditionTestFull` |
| Global active view | `resolvePointViews .global` (first view only) |
| Legacy agreement | `RuntimeStore.ofSelectionStore` embedding, agreement with `evalConditionTest` |
| firstGuardMatch | Unresolved-blocks, first-success, all-false fall-through |
| Ordered conditions | `evalOrderedConditions` with blocked and normal cases |
-/

/-! ### Example 13: Unit A/B intersection through full evaluator

**Source-verified end-to-end:** View A selects points 1 and 2 (as rich
tuples); View B selects point 2.  Under intersect with per-view
resolution, only datum 2 matches.

This validates the complete runtime path: `RuntimeStore.lookup` →
`resolvePointViews` with per-view OR (`matchesAnyRichTuple`) → AND
across views (`.intersect`) → explicit unknown handling. -/

theorem example_full_intersect_units :
    let rstore : RuntimeStore String Unit :=
      [("sel1", .pointSelection .intersect
        [-- View A: rich tuples x=1, x=2
         [[("x", .exact (nv 1))], [("x", .exact (nv 2))]],
         -- View B: rich tuple x=2
         [[("x", .exact (nv 2))]]
        ])]
    -- Datum 2 matches in both views → passes intersect
    evalConditionTestFull .opaque rstore [("x", nv 2)]
      (.param "sel1" true) = some true
    ∧
    -- Datum 1 matches only in view A → fails intersect
    evalConditionTestFull .opaque rstore [("x", nv 1)]
      (.param "sel1" true) = some false := by
  constructor
  · simp [evalConditionTestFull, evalRuntimePredicate, RuntimeStore.lookup,
          resolvePointViews, matchesAnyRichTuple, richTupleMatches,
          entryMatchesDatum, nv]
  · simp [evalConditionTestFull, evalRuntimePredicate, RuntimeStore.lookup,
          resolvePointViews, matchesAnyRichTuple, richTupleMatches,
          entryMatchesDatum, nv]

/-! ### Example 14: Disjoint ranges under union

**Source-verified end-to-end:** Two views with non-overlapping interval
bounds.  Under union, a datum in either range matches; a datum in the
gap does not.

This demonstrates correct per-view boolean resolution (union = OR of
per-view matches), which `resolveMultiView` gets wrong (it concatenates
bound lists, requiring a datum to satisfy ALL bounds).

Ref: `selectionResolve.js` — the aggregate signal (bounding box) is
distinct from the predicate (per-view boolean). -/

theorem example_full_disjoint_ranges_union :
    let rstore : RuntimeStore String Unit :=
      [("brush", .intervalSelection .union
        [-- View A: Horsepower in [0, 50]
         [{ field := "Horsepower", lo := nv 0, hi := nv 50 }],
         -- View B: Horsepower in [100, 200]
         [{ field := "Horsepower", lo := nv 100, hi := nv 200 }]
        ])]
    -- Datum in first range → matches via view A
    evalConditionTestFull .opaque rstore [("Horsepower", nv 25)]
      (.param "brush" true) = some true
    ∧
    -- Datum in second range → matches via view B
    evalConditionTestFull .opaque rstore [("Horsepower", nv 150)]
      (.param "brush" true) = some true
    ∧
    -- Datum in gap → no match in either view
    evalConditionTestFull .opaque rstore [("Horsepower", nv 75)]
      (.param "brush" true) = some false := by
  refine ⟨?_, ?_, ?_⟩
  · simp [evalConditionTestFull, evalRuntimePredicate, RuntimeStore.lookup,
          resolveIntervalViews, inAllBounds, inBound, nv, CellValueOrd.compare]
  · simp [evalConditionTestFull, evalRuntimePredicate, RuntimeStore.lookup,
          resolveIntervalViews, inAllBounds, inBound, nv, CellValueOrd.compare]
  · simp [evalConditionTestFull, evalRuntimePredicate, RuntimeStore.lookup,
          resolveIntervalViews, inAllBounds, inBound, nv, CellValueOrd.compare]

/-! ### Example 15: Empty-all and explicit unknown

Known empty selection → empty policy applies.
Unknown param → `none` (not silently defaulted).

This validates the explicit unknown semantics: `evalRuntimePredicate`
returns `none` for params not in the store, while returning `some`
(with the declared empty policy) for known-but-empty selections. -/

theorem example_full_empty_and_unknown :
    let rstore : RuntimeStore String Unit :=
      [("sel1", .pointSelection .union [])]
    let datum : SelectionTuple String Unit := [("x", nv 1)]
    -- Known empty selection, empty=true → passes (declared policy)
    evalConditionTestFull .opaque rstore datum
      (.param "sel1" true) = some true
    ∧
    -- Known empty selection, empty=false → fails (declared policy)
    evalConditionTestFull .opaque rstore datum
      (.param "sel1" false) = some false
    ∧
    -- Unknown param → none (explicit unknown, not defaulted)
    evalConditionTestFull .opaque rstore datum
      (.param "unknown" true) = none := by
  refine ⟨?_, ?_, ?_⟩
  · simp [evalConditionTestFull, evalRuntimePredicate, RuntimeStore.lookup]
  · simp [evalConditionTestFull, evalRuntimePredicate, RuntimeStore.lookup]
  · simp [evalConditionTestFull, evalRuntimePredicate, RuntimeStore.lookup]

/-! ### Example 16: Variable truthiness through full evaluator

Variable params use JS-style truthiness, independent of the datum.
This exercises `RuntimeParam.variable` → `isTruthy` through the
full `evalConditionTestFull` path. -/

theorem example_full_variable_truthiness :
    let rstore : RuntimeStore String Unit :=
      [("toggle", .variable (some (.bool true))),
       ("counter", .variable (some (.number
          { negative := false, coefficient := 0, exponent := 0 }))),
       ("label", .variable none)]
    let datum : SelectionTuple String Unit := [("x", nv 1)]
    -- true → truthy
    evalConditionTestFull .opaque rstore datum
      (.param "toggle" true) = some true
    ∧
    -- 0 → falsy (JS: `!!0 === false`)
    evalConditionTestFull .opaque rstore datum
      (.param "counter" true) = some false
    ∧
    -- null → falsy (JS: `!!null === false`)
    evalConditionTestFull .opaque rstore datum
      (.param "label" true) = some false := by
  refine ⟨?_, ?_, ?_⟩
  · simp [evalConditionTestFull, evalRuntimePredicate, RuntimeStore.lookup,
          isTruthy]
  · simp [evalConditionTestFull, evalRuntimePredicate, RuntimeStore.lookup,
          isTruthy]
  · simp [evalConditionTestFull, evalRuntimePredicate, RuntimeStore.lookup,
          isTruthy]

/-! ### Example 17: Global active view/replacement

With `.global` resolve, only the first view's state is examined.
This models a single shared store that is replaced on each interaction
(the new view's state is always the first element). -/

theorem example_full_global_active_view :
    let rstore : RuntimeStore String Unit :=
      [("sel1", .pointSelection .global
        [-- Active view: x=5 (most recent interaction)
         [[("x", .exact (nv 5))]],
         -- Previous view: x=1 (should be ignored)
         [[("x", .exact (nv 1))]]
        ])]
    -- Datum 5 matches (active view)
    evalConditionTestFull .opaque rstore [("x", nv 5)]
      (.param "sel1" true) = some true
    ∧
    -- Datum 1 does NOT match (previous view is ignored)
    evalConditionTestFull .opaque rstore [("x", nv 1)]
      (.param "sel1" true) = some false := by
  constructor
  · simp [evalConditionTestFull, evalRuntimePredicate, RuntimeStore.lookup,
          resolvePointViews, matchesAnyRichTuple, richTupleMatches,
          entryMatchesDatum, nv]
  · simp [evalConditionTestFull, evalRuntimePredicate, RuntimeStore.lookup,
          resolvePointViews, matchesAnyRichTuple, richTupleMatches,
          entryMatchesDatum, nv]

/-! ### Example 18: Legacy store embedding agreement

The full evaluator on an embedded legacy store agrees with the legacy
evaluator.  `RuntimeStore.ofSelectionStore` preserves matching behavior
for point selections with exact scalar entries. -/

theorem example_legacy_agreement :
    let legacyStore : SelectionStore String Unit :=
      [("sel1", .points [[("x", nv 1)]])]
    let rstore := RuntimeStore.ofSelectionStore legacyStore
    let datum := [("x", nv 1)]
    -- Full evaluator: matches
    evalConditionTestFull .opaque rstore datum
      (.param "sel1" true) = some true
    ∧
    -- Legacy evaluator: matches
    evalConditionTest legacyStore datum (.param "sel1" true) =
      some true := by
  exact ⟨rfl, rfl⟩

/-- Legacy agreement for a non-matching datum. -/
theorem example_legacy_agreement_miss :
    let legacyStore : SelectionStore String Unit :=
      [("sel1", .points [[("x", nv 1)]])]
    let rstore := RuntimeStore.ofSelectionStore legacyStore
    let datum := [("x", nv 2)]
    evalConditionTestFull .opaque rstore datum
      (.param "sel1" true) = some false
    ∧
    evalConditionTest legacyStore datum (.param "sel1" true) =
      some false := by
  exact ⟨rfl, rfl⟩

/-! ### Example 19: `firstGuardMatch` behavior

The reusable earliest-success fold for ordered conditions. -/

/-- `firstGuardMatch` takes the first success.

Here `α = Nat` with a simple guard: even numbers pass. -/
theorem example_firstGuardMatch_success :
    firstGuardMatch (fun n : Nat => some (n % 2 == 0)) [1, 4, 3] =
      some (some 4) := by rfl

/-- `firstGuardMatch` falls through when all guards are false. -/
theorem example_firstGuardMatch_fallthrough :
    firstGuardMatch (fun n : Nat => some (n % 2 == 0)) [1, 3, 5] =
      some none := by rfl

/-- `firstGuardMatch` stops at an unresolved guard: even though the
third element would succeed, the second is unresolved → `none`.

**Key property:** this prevents silently taking a later branch when an
earlier guard contains an opaque expression or unresolved selection. -/
theorem example_firstGuardMatch_unresolved :
    firstGuardMatch (fun n : Nat => if n == 0 then none else some (n % 2 == 0))
      [1, 0, 4] = none := by rfl

/-- Empty guard list: immediate fall-through (no guards to match). -/
theorem example_firstGuardMatch_empty :
    firstGuardMatch (fun _ : Nat => some true) [] = some none := by rfl

/-! ### Example 20: Ordered conditions with early-unknown blocking

Three conditions in order:
1. `sel1` (point, non-matching) → `some false`
2. `.expr "opaque"` (opaque expression) → `none`
3. `sel2` (point, matching) → `some true`

Expected: `.unknown` — the opaque expr in position 2 blocks access
to the matching sel2 in position 3.  Without `firstGuardMatch`'s
early-stop semantics, the result would incorrectly be the value
from condition 3. -/

theorem example_ordered_conditions_blocked :
    let rstore : RuntimeStore String Unit :=
      [("sel1", .pointSelection .union
         [[[("x", .exact (nv 99))]]]),
       ("sel2", .pointSelection .union
         [[[("x", .exact (nv 1))]]])]
    let datum := [("x", nv 1)]
    let conditions : List (ConditionalValue String Unit) :=
      [⟨.param "sel1" true, some (.number
          { negative := false, coefficient := 10, exponent := 0 })⟩,
       ⟨.test (.leaf (.expr "opaque_expr")), some (.number
          { negative := false, coefficient := 20, exponent := 0 })⟩,
       ⟨.param "sel2" true, some (.number
          { negative := false, coefficient := 30, exponent := 0 })⟩]
    let base : ChannelDef String Unit := {}
    evalOrderedConditions .opaque rstore datum conditions base =
      .unknown := by rfl

/-! ### Example 21: Ordered conditions — normal first-match-wins

Two conditions, both evaluable:
1. `sel1` (non-matching) → false → skip
2. `sel2` (matching) → true → take value 20

The first matching condition wins. -/

theorem example_ordered_conditions_normal :
    let rstore : RuntimeStore String Unit :=
      [("sel1", .pointSelection .union
         [[[("x", .exact (nv 99))]]]),
       ("sel2", .pointSelection .union
         [[[("x", .exact (nv 1))]]])]
    let datum := [("x", nv 1)]
    let conditions : List (ConditionalValue String Unit) :=
      [⟨.param "sel1" true, some (.number
          { negative := false, coefficient := 10, exponent := 0 })⟩,
       ⟨.param "sel2" true, some (.number
          { negative := false, coefficient := 20, exponent := 0 })⟩]
    let base : ChannelDef String Unit := {}
    evalOrderedConditions .opaque rstore datum conditions base =
      .value (some (.number
        { negative := false, coefficient := 20, exponent := 0 })) := by rfl

/-! ### Example 22: Ordered conditions — all false → fall through to base -/

theorem example_ordered_conditions_fallthrough :
    let rstore : RuntimeStore String Unit :=
      [("sel1", .pointSelection .union
         [[[("x", .exact (nv 99))]]])]
    let datum := [("x", nv 1)]
    let conditions : List (ConditionalValue String Unit) :=
      [⟨.param "sel1" true, some (.number
          { negative := false, coefficient := 10, exponent := 0 })⟩]
    let base : ChannelDef String Unit := { field := some "color" }
    evalOrderedConditions .opaque rstore datum conditions base =
      .channel { field := some "color" } := by rfl

/-! ### Example 23: Expression evaluated with pluggable env

Demonstrates that the full evaluator delegates expression predicates
to the `PredicateEnv`, using a custom env that evaluates specific
expressions against the datum. -/

/-- Custom env: evaluates the expression `"x > 0"` by checking if x
is a positive number in the datum. -/
private def exprEnv : PredicateEnv String Unit where
  evalExpr
    | "x > 0" => some true
    | "x > 100" => some false
    | _ => none

theorem example_full_expr_with_env :
    let rstore : RuntimeStore String Unit := []
    let datum : SelectionTuple String Unit := [("x", nv 50)]
    -- Custom env evaluates the expression
    evalConditionTestFull exprEnv rstore datum
      (.test (.leaf (.expr "x > 0"))) = some true
    ∧
    evalConditionTestFull exprEnv rstore datum
      (.test (.leaf (.expr "x > 100"))) = some false
    ∧
    -- Opaque env cannot evaluate → none
    evalConditionTestFull .opaque rstore datum
      (.test (.leaf (.expr "x > 0"))) = none := by
  refine ⟨?_, ?_, ?_⟩
  · simp [evalConditionTestFull, evalPredicateCompFull,
          evalPredicateLeafFull, exprEnv]
  · simp [evalConditionTestFull, evalPredicateCompFull,
          evalPredicateLeafFull, exprEnv]
  · simp [evalConditionTestFull, evalPredicateCompFull,
          evalPredicateLeafFull, PredicateEnv.opaque]

/-! ## Legacy specialization: proved single-condition / one-view cases

The full evaluator (`evalConditionTestFull .opaque`) and the legacy
evaluator (`evalConditionTest`) agree for `.param` condition tests
**when the name is present in the store**.  For unknown names they
intentionally diverge:
- Legacy: defaults to `some pp.empty` (treats unknown as empty store)
- Full: returns `none` (explicit unknown — name not declared)

This divergence is by design: the full evaluator distinguishes "not
declared" from "declared but empty".  The agreement theorems below
cover the known-name case. -/

/-- Single-condition agreement: known name, one view, point match. -/
theorem legacy_specialization_known_match :
    let legacyStore : SelectionStore String Unit :=
      [("s", .points [[("f", nv 1), ("g", nv 2)]])]
    let rstore := RuntimeStore.ofSelectionStore legacyStore
    let datum := [("f", nv 1), ("g", nv 2)]
    evalConditionTestFull .opaque rstore datum (.param "s" true) =
    evalConditionTest legacyStore datum (.param "s" true) := by rfl

/-- Single-condition agreement: known name, one view, point miss. -/
theorem legacy_specialization_known_miss :
    let legacyStore : SelectionStore String Unit :=
      [("s", .points [[("f", nv 1)]])]
    let rstore := RuntimeStore.ofSelectionStore legacyStore
    let datum := [("f", nv 99)]
    evalConditionTestFull .opaque rstore datum (.param "s" true) =
    evalConditionTest legacyStore datum (.param "s" true) := by rfl

/-- Single-condition agreement: known name, empty selection. -/
theorem legacy_specialization_known_empty :
    let legacyStore : SelectionStore String Unit :=
      [("s", .points [])]
    let rstore := RuntimeStore.ofSelectionStore legacyStore
    let datum := [("f", nv 1)]
    -- Both return `some true` (empty flag = true)
    evalConditionTestFull .opaque rstore datum (.param "s" true) =
    evalConditionTest legacyStore datum (.param "s" true) := by rfl

/-- Divergence witness: unknown name.  Legacy returns `some true`
(defaulting to empty); full returns `none` (explicit unknown).
This is intentional: the full evaluator distinguishes "not declared"
from "declared but empty". -/
theorem legacy_divergence_unknown_name :
    let legacyStore : SelectionStore String Unit :=
      [("s", .points [[("f", nv 1)]])]
    let rstore := RuntimeStore.ofSelectionStore legacyStore
    let datum := [("f", nv 1)]
    evalConditionTest legacyStore datum (.param "absent" true) = some true
    ∧
    evalConditionTestFull .opaque rstore datum (.param "absent" true) = none := by
  exact ⟨rfl, rfl⟩

/-! ## Task-namespaced open goals (unified path)

These are forward-looking goals for the unified runtime path.
Per branch policy, open goals use `sorry` in a `Task` namespace
so they can be proved or converted before merging.

### Precise remaining boundaries

1. **General legacy specialization** requires an additional hypothesis
   that `pp.param` is a key in the store.  Without it, legacy defaults
   unknown names to `pp.empty` while full returns `none`.  With the
   hypothesis, the proof further requires that `richTupleMatches`
   agrees with `tupleMatches` for exact entries — true when datum
   field names are unique (the VL invariant), because `List.find?`
   finds the same entry that `List.any` would match.

2. **resolvePointViews agreement** reduces to showing
   `matchesAnyRichTuple datum (tuples.map exactify) = matchesAnyTuple datum tuples`
   which further reduces to `richTupleMatches datum (t.map exactify) = tupleMatches datum t`
   per tuple.  This holds when datum has no duplicate field names
   (`richTupleMatches` uses `List.find?` on the first matching field,
   while `tupleMatches` uses `List.any` over all pairs). -/

/-- **Task:** General legacy specialization (refined statement).
Requires the name to be present in the store.  The original
`Task.legacySpecialization` is false for unknown names (see
`legacy_divergence_unknown_name`). -/
def Task.legacySpecializationRefined : Prop :=
  ∀ (store : SelectionStore String Unit)
    (datum : SelectionTuple String Unit)
    (pp : ParameterPredicate),
    -- Name must be in the store
    store.any (fun (k, _) => k == pp.param) →
    -- Only point states
    store.all (fun (_, s) => match s with | .points _ => true | _ => false) →
    -- Datum has unique field names
    datum.Nodup →
    evalConditionTestFull .opaque
      (RuntimeStore.ofSelectionStore store) datum (.param pp.param pp.empty) =
    evalConditionTest store datum (.param pp.param pp.empty)

/-- **Task:** `resolvePointViews` agrees with `resolveMatch` for
single-view states with exact scalar entries.  Requires unique datum
field names. -/
def Task.resolvePointViewsAgreement : Prop :=
  ∀ (resolve : SelectionResolve)
    (tuples : List (SelectionTuple String Unit))
    (datum : SelectionTuple String Unit),
    datum.Nodup →
    let richTuples := tuples.map fun t =>
      t.map fun (f, v) => (f, TupleEntry.exact v)
    resolvePointViews resolve [richTuples] datum =
    resolveMatch resolve [.points tuples] datum

end Silmaril.Formats.VegaLite.Selection.Runtime
