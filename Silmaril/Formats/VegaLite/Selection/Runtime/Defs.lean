module

public import Silmaril.Formats.VegaLite.Condition.Defs
public import Silmaril.Formats.VegaLite.Data.Defs

/-! # Selection runtime: state, evaluation, and small-step semantics

Executable runtime semantics for Vega-Lite v5 selections, operating
directly on the rich AST types from `VegaLite.Selection.Defs` and
`VegaLite.Condition.Defs`.

## Scope

1. **Runtime state** — `SelectionState` (point tuples or interval bounds),
   `SelectionStore` (mapping selection names to states).
2. **Selection matching** — testing whether a data tuple matches a
   selection state (point: tuple subset matching; interval: bound checking
   via `CellValueOrd`).
3. **Predicate evaluation** — evaluating `ParameterPredicate`,
   `PredicateComp`, and `ConditionTest` from `VegaLite.Condition.Defs`
   against a live selection store, using Kleene three-valued logic.
4. **Small-step semantics** — deterministic transition function `step` over
   abstract `SelectionInput` events, with `Trace` execution and
   `resolveMultiView` for multi-view resolution strategies.
5. **Conditional evaluation** — evaluating `ConditionalValue` and
   `RichChannelDef` from `VegaLite.Condition.Defs` against selection state.

## Direct elaboration

This module directly imports and uses the types from
`VegaLite.Selection.Defs` (`SelectionResolve`, `Parameter`,
`SelectionConfig`) and `VegaLite.Condition.Defs`
(`ParameterPredicate`, `PredicateComp`, `ConditionTest`,
`ConditionalValue`, `RichChannelDef`).  It defines no parallel AST.

## Event abstraction

Selection inputs (`SelectionInput`) abstract over DOM events.  The
connection to `Event.Stream` is intentional: a concrete dispatch layer
maps stream triggers to `SelectionInput` values.  This module provides
state transition semantics; event dispatch is a Vega runtime concern.

## Explicit non-claims

- DOM event propagation, capture/bubble phases
- Vega expression evaluation (predicates with `.expr` return `none`)
- Field predicate evaluation against JSON scalars (returned as `none`)
- Scale-dependent coordinate mapping for interval selections
- Browser layout / visual nearest-datum computation

## Upstream reference

Vega-Lite v5.21.0 selection semantics:
<https://vega.github.io/vega-lite/docs/selection.html>

The store model is based on the Vega selection store:
<https://vega.github.io/vega/docs/selections/#stores>

## Integration dependency

Requires `feat/vega-lite-rich-events` at `7835467b33` or later for the
rich AST types.  Phase 1 standalone work preserved at `5eac0263fb` on
`origin/otto/vega-lite-selection-semantics`.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Selection.Runtime

open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Data
open Silmaril.Formats.VegaLite.Selection
open Silmaril.Formats.VegaLite.Condition

/-! ## Runtime state types -/

/-- A selection tuple: an ordered list of field name/value pairs
projected from a data row onto a selection's declared fields.
Uses `CellValue Temporal` from `VegaLite.Data.Defs`. -/
abbrev SelectionTuple (F : Type) (Temporal : Type) := List (F × CellValue Temporal)

/-- An interval bound on a single field.  For interval selections,
each projected channel contributes one bound.  The semantics is
"lo ≤ value ≤ hi" under `CellValueOrd`. -/
structure IntervalBound (F : Type) (Temporal : Type) where
  field : F
  lo : CellValue Temporal
  hi : CellValue Temporal
  deriving DecidableEq, Repr

/-- Runtime state of a single named selection.

Mirrors the Vega selection store entries:
- `.empty` — no selection active (initial state, or after clear)
- `.points tuples` — point selection with matched data tuples
- `.intervals bounds` — interval selection with channel bounds -/
inductive SelectionState (F : Type) (Temporal : Type) where
  | empty
  | points (tuples : List (SelectionTuple F Temporal))
  | intervals (bounds : List (IntervalBound F Temporal))
  deriving DecidableEq, Repr

variable {F : Type} {Temporal : Type} in
/-- Is this state empty (no active selection)? -/
def SelectionState.isEmpty : SelectionState F Temporal → Bool
  | .empty => true
  | .points [] => true
  | .points (_ :: _) => false
  | .intervals [] => true
  | .intervals (_ :: _) => false

/-- Runtime selection store: maps selection parameter names to their
current states.  Implemented as an association list. -/
abbrev SelectionStore (F : Type) (Temporal : Type) :=
  List (String × SelectionState F Temporal)

variable {F : Type} {Temporal : Type} in
/-- Look up a selection's current state.  Returns `.empty` for
names not in the store. -/
def SelectionStore.lookup :
    SelectionStore F Temporal → String → SelectionState F Temporal
  | [], _ => .empty
  | (k, v) :: rest, name => if k == name then v else SelectionStore.lookup rest name

variable {F : Type} {Temporal : Type} in
/-- Update or insert a selection's state in the store.  Replaces the
first matching entry; appends if the name is new. -/
def SelectionStore.update :
    SelectionStore F Temporal → String → SelectionState F Temporal →
    SelectionStore F Temporal
  | [], name, state => [(name, state)]
  | (k, v) :: rest, name, state =>
    if k == name then (name, state) :: rest
    else (k, v) :: SelectionStore.update rest name state

/-! ## Point matching -/

variable {F : Type} {Temporal : Type} in
/-- Does a stored selection tuple match a data tuple?
Every field/value pair in the stored tuple must appear in the datum.
(An empty stored tuple vacuously matches any datum.) -/
def tupleMatches [BEq F] [BEq (CellValue Temporal)]
    (datum stored : SelectionTuple F Temporal) : Bool :=
  stored.all fun (f, v) => datum.any fun (f', v') => f == f' && v == v'

variable {F : Type} {Temporal : Type} in
/-- Does a data tuple match any of the stored selection tuples? -/
def matchesAnyTuple [BEq F] [BEq (CellValue Temporal)]
    (datum : SelectionTuple F Temporal)
    (tuples : List (SelectionTuple F Temporal)) : Bool :=
  tuples.any (tupleMatches datum)

variable {F : Type} {Temporal : Type} in
/-- Is a stored tuple present in the selection? (Used for toggle.) -/
def hasTuple [BEq F] [BEq (CellValue Temporal)]
    (tuples : List (SelectionTuple F Temporal))
    (target : SelectionTuple F Temporal) : Bool :=
  tuples.any fun t => tupleMatches target t

variable {F : Type} {Temporal : Type} in
/-- Remove a tuple from a point selection. (Used for toggle remove.) -/
def removeTuple [BEq F] [BEq (CellValue Temporal)]
    (tuples : List (SelectionTuple F Temporal))
    (target : SelectionTuple F Temporal) : List (SelectionTuple F Temporal) :=
  tuples.filter fun t => !tupleMatches target t

/-! ## Interval matching -/

/-- Comparison result for interval bound checking. -/
inductive CompareResult where
  | lt | eq | gt | incomparable
  deriving DecidableEq, Repr

/-- Partial ordering on cell values for interval bound checking.
Instances must be provided for the specific `Temporal` type used.
See `Thms.lean` for the `Unit` instance used in checked examples. -/
class CellValueOrd (Temporal : Type) where
  compare : CellValue Temporal → CellValue Temporal → CompareResult

variable {Temporal : Type} in
/-- Is a datum value within the interval [lo, hi]? -/
def inBound [CellValueOrd Temporal]
    (value lo hi : CellValue Temporal) : Bool :=
  match CellValueOrd.compare value lo, CellValueOrd.compare value hi with
  | .gt, .lt | .gt, .eq | .eq, .lt | .eq, .eq => true
  | _, _ => false

variable {F : Type} {Temporal : Type} in
/-- Check all interval bounds against a data tuple.  Each bound's
field must be present in the datum and the value must be within
[lo, hi]. -/
def inAllBounds [BEq F] [CellValueOrd Temporal]
    (datum : SelectionTuple F Temporal)
    (bounds : List (IntervalBound F Temporal)) : Bool :=
  bounds.all fun b =>
    match datum.find? (fun p => p.1 == b.field) with
    | some (_, v) => inBound v b.lo b.hi
    | none => false

/-! ## Selection state matching -/

variable {F : Type} {Temporal : Type} in
/-- Does a data tuple match a selection state?
- `.empty` → `false` (no active selection matches nothing)
- `.points` → datum matches at least one stored tuple
- `.intervals` → datum is within all stored bounds -/
def matchesState [BEq F] [BEq (CellValue Temporal)] [CellValueOrd Temporal]
    (datum : SelectionTuple F Temporal)
    (state : SelectionState F Temporal) : Bool :=
  match state with
  | .empty => false
  | .points tuples => matchesAnyTuple datum tuples
  | .intervals bounds => inAllBounds datum bounds

/-! ## Parameter predicate evaluation

Evaluates the `ParameterPredicate` type from `Condition.Defs` against
a live selection store.

The `empty` field (a `Bool`) controls the result when the named
selection is empty:
- `true` → match (VL v5 default: empty selections pass)
- `false` → no match

When the selection is non-empty, the datum is tested against the
stored selection state.
-/

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `ParameterPredicate` from `Condition.Defs`. -/
def evalParameterPredicate [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (pp : ParameterPredicate) : Bool :=
  let state := SelectionStore.lookup store pp.param
  if state.isEmpty then pp.empty
  else matchesState datum state

/-! ## Full predicate evaluation (Kleene three-valued logic)

Evaluates `PredicateComp` and `ConditionTest` from `Condition.Defs`.
The result is `Option Bool`:
- `some true` / `some false` — predicate fully evaluated
- `none` — predicate contains an opaque part (expression string
  or field comparison) that cannot be evaluated statically

Boolean connectives use Kleene semantics:
- `and`: `some false` if any child is `some false` (short-circuit)
- `or`: `some true` if any child is `some true` (short-circuit)
-/

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `Predicate` leaf from `Condition.Defs`.
- `.selection pp` — fully evaluated via `evalParameterPredicate`
- `.expr _` — `none` (opaque Vega expression)
- field/temporal predicates — `none` (require data/scalar bridge) -/
def evalPredicateLeaf [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    : Predicate F Temporal → Option Bool
  | .selection pp => some (evalParameterPredicate store datum pp)
  | .expr _ => none
  | .fieldEqual _ _ | .fieldOneOf _ _ | .fieldRange _ _ _
  | .fieldGt _ _ | .fieldLt _ _ | .fieldGte _ _ | .fieldLte _ _
  | .fieldValid _ | .temporal _ _ => none

/-- Three-valued AND: `some false` if any element is `some false`;
`some true` if all are `some true`; otherwise `none`. -/
def kleeneAnd : List (Option Bool) → Option Bool
  | [] => some true
  | r :: rest =>
    let accRest := kleeneAnd rest
    match r, accRest with
    | some false, _ => some false
    | _, some false => some false
    | some true, v => v
    | none, some true => none
    | none, none => none

/-- Three-valued OR: `some true` if any element is `some true`;
`some false` if all are `some false`; otherwise `none`. -/
def kleeneOr : List (Option Bool) → Option Bool
  | [] => some false
  | r :: rest =>
    let accRest := kleeneOr rest
    match r, accRest with
    | some true, _ => some true
    | _, some true => some true
    | some false, v => v
    | none, some false => none
    | none, none => none

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `PredicateComp` from `Condition.Defs` using
Kleene three-valued logic.

Uses explicit structural recursion via a `where` helper to avoid
well-founded recursion through `List.map`, ensuring clean equation
lemmas for `simp` and kernel reduction. -/
def evalPredicateComp [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    : PredicateComp F Temporal → Option Bool
  | .leaf p => evalPredicateLeaf store datum p
  | .not inner => (evalPredicateComp store datum inner).map (!·)
  | .and children => kleeneAnd (go children)
  | .or children => kleeneOr (go children)
where
  /-- Evaluate a list of `PredicateComp` to a list of `Option Bool`.
  Defined as a local helper for structural recursion on the nested
  inductive `List (PredicateComp F Temporal)`. -/
  go : List (PredicateComp F Temporal) → List (Option Bool)
    | [] => []
    | c :: cs => evalPredicateComp store datum c :: go cs

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `ConditionTest` from `Condition.Defs`.
- `.test predicate` — evaluates the `PredicateComp`
- `.param name empty` — evaluates as a `ParameterPredicate` -/
def evalConditionTest [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    : ConditionTest F Temporal → Option Bool
  | .test predicate => evalPredicateComp store datum predicate
  | .param name empty =>
    some (evalParameterPredicate store datum { param := name, empty := empty })

/-! ## Small-step semantics -/

/-- Abstract selection input events.

The connection to `Event.Stream` (from `Event.Defs`) is intentional:
a concrete event dispatch layer maps stream triggers to these inputs.

- `indicate name tuple` — select a single point (replaces existing)
- `toggle name tuple` — toggle a point in/out of the selection
- `brush name bounds` — set interval selection bounds
- `clear name` — clear all selection state for the named selection -/
inductive SelectionInput (F : Type) (Temporal : Type) where
  | indicate (name : String) (tuple : SelectionTuple F Temporal)
  | toggle (name : String) (tuple : SelectionTuple F Temporal)
  | brush (name : String) (bounds : List (IntervalBound F Temporal))
  | clear (name : String)
  deriving Repr

variable {F : Type} {Temporal : Type} in
/-- Deterministic transition function: given the current store and an
input event, produce the next store.

Transition rules (Vega-Lite v5.21.0 selection semantics):
- **indicate** — replace the selection with a singleton point
- **toggle** — if the tuple is already selected, remove it; otherwise add it
- **brush** — replace the interval bounds entirely
- **clear** — reset the named selection to `.empty` -/
def step [BEq F] [BEq (CellValue Temporal)]
    (store : SelectionStore F Temporal)
    (input : SelectionInput F Temporal) : SelectionStore F Temporal :=
  match input with
  | .indicate name tuple =>
    store.update name (.points [tuple])
  | .toggle name tuple =>
    let state := SelectionStore.lookup store name
    let tuples := match state with
      | .points ts => ts
      | _ => []
    let newTuples :=
      if hasTuple tuples tuple then removeTuple tuples tuple
      else tuples ++ [tuple]
    store.update name (.points newTuples)
  | .brush name bounds =>
    store.update name (.intervals bounds)
  | .clear name =>
    store.update name .empty

/-- A trace of selection inputs. -/
abbrev Trace (F : Type) (Temporal : Type) := List (SelectionInput F Temporal)

variable {F : Type} {Temporal : Type} in
/-- Execute a trace from a given initial store. -/
def runTrace [BEq F] [BEq (CellValue Temporal)]
    (trace : Trace F Temporal)
    (store : SelectionStore F Temporal) : SelectionStore F Temporal :=
  trace.foldl step store

variable {F : Type} {Temporal : Type} in
/-- Execute a trace from an empty store. -/
def runTraceEmpty [BEq F] [BEq (CellValue Temporal)]
    (trace : Trace F Temporal) : SelectionStore F Temporal :=
  runTrace trace []

/-! ## Multi-view resolution

VL v5 `resolve` determines how selections combine across views.
Uses `SelectionResolve` from `Selection.Defs`. -/

variable {F : Type} {Temporal : Type} in
/-- Resolve selection stores from multiple views.
- `.global` — take the first (all views share one store)
- `.union` — merge point tuples and interval bounds
- `.intersect` — intersect point tuples (identity for intervals) -/
def resolveMultiView [BEq F] [BEq (CellValue Temporal)]
    (resolve : SelectionResolve)
    (stores : List (SelectionState F Temporal))
    : SelectionState F Temporal :=
  match resolve, stores with
  | _, [] => .empty
  | .global, s :: _ => s
  | .union, states =>
    states.foldl (fun acc s =>
      match acc, s with
      | .empty, s' => s'
      | s', .empty => s'
      | .points ts1, .points ts2 => .points (ts1 ++ ts2)
      | .intervals bs1, .intervals bs2 => .intervals (bs1 ++ bs2)
      | _, _ => acc
    ) .empty
  | .intersect, s :: rest =>
    rest.foldl (fun acc s' =>
      match acc, s' with
      | .empty, _ | _, .empty => .empty
      | .points ts1, .points ts2 =>
        .points (ts1.filter fun t => ts2.any fun t' => t == t')
      | .intervals bs1, .intervals bs2 =>
        .intervals (bs1 ++ bs2)
      | _, _ => .empty
    ) s

/-! ## Conditional encoding evaluation -/

/-- Result of evaluating a `RichChannelDef` against selection state. -/
inductive ChannelResult (F : Type) (Temporal : Type) where
  /-- The conditional value applies (condition was true). -/
  | value (v : Json.Scalar Json.Decimal)
  /-- The base channel def applies (no condition, or condition was false). -/
  | channel (ch : ChannelDef F Temporal)
  /-- The condition was opaque (contained an expression or field predicate). -/
  | unknown
  deriving Repr

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `ConditionalValue` from `Condition.Defs` against
selection state.  Returns `some true/false` or `none` for opaque. -/
def evalConditionalValue [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (cv : ConditionalValue F Temporal) : Option Bool :=
  evalConditionTest store datum cv.condition

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `RichChannelDef` from `Condition.Defs` against
selection state.

- No condition → base channel def
- Condition true → conditional value
- Condition false → base channel def
- Condition opaque → `unknown` -/
def evalRichChannelDef [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (rch : RichChannelDef F Temporal) : ChannelResult F Temporal :=
  match rch.condition with
  | none => .channel rch.base
  | some cv =>
    match evalConditionalValue store datum cv with
    | some true => .value cv.value
    | some false => .channel rch.base
    | none => .unknown

end Silmaril.Formats.VegaLite.Selection.Runtime
