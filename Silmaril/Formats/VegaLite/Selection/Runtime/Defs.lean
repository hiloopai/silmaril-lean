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

## Known gaps (coordinate with integrator)

The following upstream behaviors are **documented but not yet modeled**.
They are not silently dropped: each is flagged here and in the project
note (`docs/projects/vega-lite-selection-semantics.md`) for integration
coordination.

1. **Conditional shape and precedence** (`channeldef.ts`,
   `compile/mark/encode/conditional.ts`).
   The condition structure is channel-dependent:
   - Outer field/datum encoding: accepts an array of value conditionals
   - Outer value encoding: accepts a single field or datum condition
     (where the channel allows) or a value list
   - Evaluation order: conditions in array order, then invalid-value
     rule (if applicable), then base encoding
   `RichChannelDef` from `Condition.Defs` now supports an ordered list
   of conditions (`Option (List (ConditionalValue ...))`).
   `evalOrderedConditions` evaluates them with first-match-wins and
   early-unknown blocking via `firstGuardMatch`.
   **Remaining:** distinguishing value/field/datum conditional forms.

2. **Wire types depend on channel.**
   VL v5 conditional values are typed per channel (color → string,
   opacity → number, etc.). Additionally, conditional forms include
   field references and datum references, not just constant values.
   Our `ConditionalValue.value : Json.Scalar Decimal` covers only
   constant scalars with no channel-type validation.
   **Requires** enriching `ConditionalValue` in `Condition.Defs`.

## Pluggable evaluation

The base evaluator (`evalPredicateLeaf`, `evalPredicateComp`, etc.)
returns `none` for non-selection predicates.  The `PredicateEnv`
structure and `*With` variants (`evalPredicateLeafWith`, etc.) accept
pluggable callbacks for expression and field predicate evaluation.
`PredicateEnv.opaque = {}` recovers exactly the base behavior (proved
as `evalPredicateLeafWith_opaque` in `Thms.lean`).

## Explicit parameter outcomes

`ParamStore.lookup` defaults missing names to `.selection .empty`,
conflating "unknown param" with "empty selection."
`ParamLookupResult` / `ParamStore.lookupExplicit` /
`evalParamConditionExplicit` make this distinction explicit: unknown
params return `none` instead of silently applying the empty policy.

## Explicit non-claims

- DOM event propagation, capture/bubble phases
- Vega expression evaluation (returned as `none` by default; evaluable
  with a custom `PredicateEnv`)
- Field predicate evaluation against JSON scalars (returned as `none`
  by default; evaluable with a custom `PredicateEnv`)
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

/-- Range inclusion kind for interval bounds and binned entries.

Vega's selection store uses four range types (from `selectionTest.js`):
- `R` (`.incInc`): `[lo, hi]` — continuous interval brush (default)
- `R-RE` (`.incExc`): `[lo, hi)` — binned field projections
- `R-E` (`.excExc`): `(lo, hi)` — strict exclusion
- `R-LE` (`.excInc`): `(lo, hi]` — left-exclusive

The default `.incInc` matches the continuous brush case (the most
common interval selection). Binned fields in point selections use
`.incExc`. -/
inductive RangeKind where
  | incInc  -- [lo, hi]
  | incExc  -- [lo, hi)
  | excExc  -- (lo, hi)
  | excInc  -- (lo, hi]
  deriving DecidableEq, Repr

/-- A selection tuple: an ordered list of field name/value pairs
projected from a data row onto a selection's declared fields.
Uses `CellValue Temporal` from `VegaLite.Data.Defs`. -/
abbrev SelectionTuple (F : Type) (Temporal : Type) := List (F × CellValue Temporal)

/-- A single entry in a selection tuple, following Vega's
`selectionTest.js` entry types:

- `.exact v` — type `E` with scalar: `datum[field] === value`
- `.member vs` — type `E` with array: `values.includes(datum[field])`
- `.range lo hi kind` — types `R`/`R-RE`/`R-E`/`R-LE`: range check

The basic `SelectionTuple` above uses only scalar exact values (the
common case).  `RichTuple` below supports all three. -/
inductive TupleEntry (Temporal : Type) where
  /-- Scalar equality (E type, scalar value). -/
  | exact (value : CellValue Temporal)
  /-- Array membership (E type, array value): datum value must be
  in the list.  Vega's `selectionTest.js` checks
  `Array.isArray(value) ? value.indexOf(dval) >= 0 : dval === value`. -/
  | member (values : List (CellValue Temporal))
  /-- Range check (R/R-RE/R-E/R-LE types). Default `.incExc` matches
  the binned projection case (`R-RE`). -/
  | range (lo hi : CellValue Temporal) (kind : RangeKind := .incExc)
  deriving DecidableEq, Repr

/-- A rich selection tuple with support for binned range entries.
Each field may have either an exact value or a range bound. -/
abbrev RichTuple (F : Type) (Temporal : Type) := List (F × TupleEntry Temporal)

/-- An interval bound on a single field.  For interval selections,
each projected channel contributes one bound.

The `kind` determines endpoint inclusion (default: `.incInc` for
continuous brush selections).  Binned field projections use `.incExc`
(half-open `[lo, hi)`).  See `RangeKind` for the full set. -/
structure IntervalBound (F : Type) (Temporal : Type) where
  field : F
  lo : CellValue Temporal
  hi : CellValue Temporal
  kind : RangeKind := .incInc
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
/-- Is a datum value within a range defined by `lo`, `hi` and `kind`?

The `kind` parameter determines endpoint inclusion:
- `.incInc` → `lo ≤ value ≤ hi` (default, continuous brush)
- `.incExc` → `lo ≤ value < hi` (binned projections)
- `.excExc` → `lo < value < hi`
- `.excInc` → `lo < value ≤ hi`

Uses pure pattern matching for clean `simp` reduction. -/
def inBound [CellValueOrd Temporal]
    (value lo hi : CellValue Temporal)
    (kind : RangeKind := .incInc) : Bool :=
  match kind, CellValueOrd.compare value lo, CellValueOrd.compare value hi with
  -- incInc: lo ≤ value ≤ hi
  | .incInc, .gt, .lt | .incInc, .gt, .eq
  | .incInc, .eq, .lt | .incInc, .eq, .eq => true
  -- incExc: lo ≤ value < hi
  | .incExc, .gt, .lt | .incExc, .eq, .lt => true
  -- excExc: lo < value < hi
  | .excExc, .gt, .lt => true
  -- excInc: lo < value ≤ hi
  | .excInc, .gt, .lt | .excInc, .gt, .eq => true
  | _, _, _ => false

variable {F : Type} {Temporal : Type} in
/-- Check all interval bounds against a data tuple.  Each bound's
field must be present in the datum and the value must be within
the range defined by the bound's `kind`. -/
def inAllBounds [BEq F] [CellValueOrd Temporal]
    (datum : SelectionTuple F Temporal)
    (bounds : List (IntervalBound F Temporal)) : Bool :=
  bounds.all fun b =>
    match datum.find? (fun p => p.1 == b.field) with
    | some (_, v) => inBound v b.lo b.hi b.kind
    | none => false

/-! ## Rich tuple matching

Vega's `selectionTest.js` supports three entry types per field in a
selection store tuple.  The basic `tupleMatches` above handles only
scalar exact equality (the common non-binned point case).  These
functions handle the full `TupleEntry` type. -/

variable {Temporal : Type} in
/-- Does a datum value match a tuple entry?
- `.exact v` — scalar equality: `datumValue == v`
- `.member vs` — array membership: `datumValue ∈ vs`
- `.range lo hi kind` — range check under `CellValueOrd` -/
def entryMatchesDatum [BEq (CellValue Temporal)] [CellValueOrd Temporal]
    (datumValue : CellValue Temporal) : TupleEntry Temporal → Bool
  | .exact v => datumValue == v
  | .member vs => vs.any (datumValue == ·)
  | .range lo hi kind => inBound datumValue lo hi kind

variable {F : Type} {Temporal : Type} in
/-- Does a data tuple match a rich (possibly binned) selection tuple?
Every entry in the stored tuple must match the datum: exact entries
use `BEq`, range entries use `inBound` with the entry's `RangeKind`. -/
def richTupleMatches [BEq F] [BEq (CellValue Temporal)] [CellValueOrd Temporal]
    (datum : SelectionTuple F Temporal)
    (stored : RichTuple F Temporal) : Bool :=
  stored.all fun (f, entry) =>
    match datum.find? (fun p => p.1 == f) with
    | some (_, v) => entryMatchesDatum v entry
    | none => false

variable {F : Type} {Temporal : Type} in
/-- Does a data tuple match any of the stored rich selection tuples? -/
def matchesAnyRichTuple [BEq F] [BEq (CellValue Temporal)] [CellValueOrd Temporal]
    (datum : SelectionTuple F Temporal)
    (tuples : List (RichTuple F Temporal)) : Bool :=
  tuples.any (richTupleMatches datum)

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

/-! ## Variable parameter support

VL v5 has two kinds of params:
- **Variable params** (`{name, value}` without `select`) — simple
  value bindings.  `{param: "name"}` evaluates JS-style truthiness
  of the bound value.
- **Selection params** (`{name, select, ...}`) — interactive selections.
  `{param: "name"}` checks selection membership.

The `ParamValue` type distinguishes these.  The existing `SelectionStore`
handles only selection params; `ParamStore` handles both. -/

/-- Runtime value of a named parameter.
- `.variable v` — a simple value binding; condition tests JS-style truthiness
- `.selection s` — a selection store entry; condition tests datum membership -/
inductive ParamValue (F : Type) (Temporal : Type) where
  | variable (value : Json.Scalar Json.Decimal)
  | selection (state : SelectionState F Temporal)
  deriving Repr

/-- Runtime parameter store: maps param names to their values.
Extends `SelectionStore` to handle both variable and selection params. -/
abbrev ParamStore (F : Type) (Temporal : Type) :=
  List (String × ParamValue F Temporal)

variable {F : Type} {Temporal : Type} in
/-- Look up a param's current value.  Returns `.selection .empty` for
names not in the store (consistent with `SelectionStore.lookup`). -/
def ParamStore.lookup :
    ParamStore F Temporal → String → ParamValue F Temporal
  | [], _ => .selection .empty
  | (k, v) :: rest, name =>
    if k == name then v else ParamStore.lookup rest name

/-- JavaScript-style truthiness for JSON scalar values.

- `none` (null) → `false`
- `some (.bool b)` → `b`
- `some (.number d)` → `d.coefficient ≠ 0`
- `some (.string s)` → `s` is non-empty

This matches the VL v5 behavior for variable (non-selection)
parameter condition tests: the compiled predicate is `!!param`
(double boolean coercion). -/
def isTruthy : Json.Scalar Json.Decimal → Bool
  | none => false
  | some (.bool b) => b
  | some (.number d) => d.coefficient != 0
  | some (.string s) => !s.isEmpty

variable {F : Type} {Temporal : Type} in
/-- Evaluate a parameter condition against a param store, handling
both variable and selection params.

For variable params: returns `some (isTruthy value)`.
For selection params: delegates to `evalParameterPredicate`.

This distinguishes the two param kinds that VL v5 supports, unlike
`evalParameterPredicate` which assumes all params are selections. -/
def evalParamCondition [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (pstore : ParamStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (pp : ParameterPredicate) : Option Bool :=
  match ParamStore.lookup pstore pp.param with
  | .variable value => some (isTruthy value)
  | .selection state =>
    some (if state.isEmpty then pp.empty
          else matchesState datum state)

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
Uses `SelectionResolve` from `Selection.Defs`.

### Two-phase resolution (upstream model)

### Upstream model (Vega `selectionResolve.js`)

The **predicate** evaluation is: within each unit (view), OR the store
entries (any entry match suffices); across units, AND (intersect) or OR
(union) the per-unit results.

This is distinct from the **aggregate signal** in `selectionResolve.js`
which computes `[min(lo), max(hi)]` (union) or `[max(lo), min(hi)]`
(intersect) for brush/mark rendering.  Do NOT collapse disjoint
per-unit ranges to their bounding box for the predicate — the aggregate
signal controls visual appearance, not data-row filtering.

Concretely: unit A selects points {1, 2}; unit B selects point {2}.
Under intersect, only datum 2 matches (OR entries per unit, AND units).

### Store-level vs predicate-level resolution

The `resolveMultiView` function below combines **stores**.  This is
correct for `.global` and `.union` but **incorrect for `.intersect`**:
intersection means "datum matches in ALL views," not "same tuple exists
in all stores."

**Example:** View 1 selects `color=red`, View 2 selects
`shape=circle`.  Store-level intersection yields empty (no common
tuple), but a datum with both `color=red, shape=circle` should match.

Use `resolveMatch` below for correct predicate-level semantics. -/

variable {F : Type} {Temporal : Type} in
/-- **Deprecated for predicate evaluation.**  Combine selection stores
from multiple views at the store level.

For **point** `.global` and `.union`, this function is correct (it
concatenates tuple lists, and `matchesAnyTuple` on the result is
equivalent to per-view OR).

For **interval** `.union` and `.intersect`, this function concatenates
bound lists, making the two strategies indistinguishable: `inAllBounds`
on the concatenated list is AND in both cases.  This conflates the
per-view boolean semantics (union = OR, intersect = AND of per-view
matches).  The upstream aggregate signal in `selectionResolve.js`
computes per-field bounding ranges for brush/mark rendering, which is
distinct from the predicate test.

For **point** `.intersect`, this function structurally intersects
stored tuples, which is not the same as requiring a datum to match in
all views (cross-field selections fail incorrectly).

**Use `resolveMatch` for all predicate evaluation.** -/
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

variable {F : Type} {Temporal : Type} in
/-- Does a datum match a selection across multiple views under the
given resolution strategy?

This is the **correct** multi-view resolution: it evaluates the
selection predicate per-view and combines the **boolean** results.

- `.global` — match against the first view's state
- `.union` — match if the datum matches in ANY view
- `.intersect` — match if the datum matches in ALL non-empty views
  (empty views pass, following VL v5's default `empty: true` policy;
  callers with `empty: false` should pre-filter empty views)

Unlike `resolveMultiView` (which combines stores), this correctly
handles the case where different views select on different fields. -/
def resolveMatch [BEq F] [BEq (CellValue Temporal)] [CellValueOrd Temporal]
    (resolve : SelectionResolve)
    (viewStates : List (SelectionState F Temporal))
    (datum : SelectionTuple F Temporal)
    : Bool :=
  match resolve, viewStates with
  | _, [] => false
  | .global, s :: _ => matchesState datum s
  | .union, states => states.any (matchesState datum)
  | .intersect, states => states.all fun s =>
      s.isEmpty || matchesState datum s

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
selection state.  Evaluates conditions in array order (first-match-wins)
using `firstGuardMatch` semantics.

- No condition / empty list → base channel def
- First condition true → its value
- All conditions false → base channel def
- Earlier condition opaque → `unknown` -/
def evalRichChannelDef [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (rch : RichChannelDef F Temporal) : ChannelResult F Temporal :=
  match rch.condition with
  | none => .channel rch.base
  | some cvs =>
    match firstGuardMatch (fun cv => evalConditionalValue store datum cv) cvs with
    | some (some cv) => .value cv.value
    | some none => .channel rch.base
    | none => .unknown

/-! ## Pluggable predicate evaluation

The base `evalPredicateLeaf` returns `none` for all non-selection
predicates (expressions, field comparisons, temporal predicates).  The
`PredicateEnv` structure provides pluggable callbacks so that callers
with an expression environment or a cell-value-to-JSON-scalar bridge
can evaluate more predicates.

The `PredicateEnv.opaque` instance recovers exactly the base behavior:
all non-selection predicates return `none`.  This equivalence is proved
in `Thms.lean` (`evalPredicateLeafWith_opaque`). -/

/-- Environment for evaluating non-selection predicate leaves.

Plug in callbacks for Vega expressions and field/temporal predicates.
Every callback defaults to `fun _ => none` (opaque: cannot evaluate).

The `opaque` instance (`PredicateEnv.opaque = {}`) recovers exactly
the behavior of `evalPredicateLeaf`.  Custom instances can evaluate
more predicates; see `evalPredicateLeafWith`. -/
structure PredicateEnv (F : Type) (Temporal : Type) where
  /-- Evaluate an opaque Vega expression string.
  Default: `none` (cannot evaluate statically). -/
  evalExpr : String → Option Bool := fun _ => none
  /-- Evaluate a non-selection, non-expression predicate leaf against
  a datum tuple.  Called for field predicates (`.fieldEqual`,
  `.fieldOneOf`, `.fieldRange`, `.fieldGt`, `.fieldLt`, `.fieldGte`,
  `.fieldLte`, `.fieldValid`) and temporal predicates (`.temporal`).
  Default: `none` (cannot evaluate without a data/scalar bridge). -/
  evalFieldPred : Predicate F Temporal → SelectionTuple F Temporal →
      Option Bool := fun _ _ => none

variable {F : Type} {Temporal : Type} in
/-- The opaque environment: all non-selection predicates return `none`.
Recovers exactly the behavior of `evalPredicateLeaf`.
See `evalPredicateLeafWith_opaque` in `Thms.lean`. -/
def PredicateEnv.opaque : PredicateEnv F Temporal := {}

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `Predicate` leaf with a pluggable environment.
- `.selection pp` — always fully evaluated (independent of env)
- `.expr s` — delegated to `env.evalExpr`
- field/temporal predicates — delegated to `env.evalFieldPred`

**Specialization:** `evalPredicateLeafWith .opaque = evalPredicateLeaf`
(proved as `evalPredicateLeafWith_opaque` in `Thms.lean`). -/
def evalPredicateLeafWith [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (env : PredicateEnv F Temporal)
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    : Predicate F Temporal → Option Bool
  | .selection pp => some (evalParameterPredicate store datum pp)
  | .expr s => env.evalExpr s
  | .fieldEqual f v => env.evalFieldPred (.fieldEqual f v) datum
  | .fieldOneOf f vs => env.evalFieldPred (.fieldOneOf f vs) datum
  | .fieldRange f mn mx => env.evalFieldPred (.fieldRange f mn mx) datum
  | .fieldGt f v => env.evalFieldPred (.fieldGt f v) datum
  | .fieldLt f v => env.evalFieldPred (.fieldLt f v) datum
  | .fieldGte f v => env.evalFieldPred (.fieldGte f v) datum
  | .fieldLte f v => env.evalFieldPred (.fieldLte f v) datum
  | .fieldValid f => env.evalFieldPred (.fieldValid f) datum
  | .temporal f v => env.evalFieldPred (.temporal f v) datum

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `PredicateComp` with a pluggable environment, using
Kleene three-valued logic.  Structural recursion via `where` helper. -/
def evalPredicateCompWith [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (env : PredicateEnv F Temporal)
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    : PredicateComp F Temporal → Option Bool
  | .leaf p => evalPredicateLeafWith env store datum p
  | .not inner => (evalPredicateCompWith env store datum inner).map (!·)
  | .and children => kleeneAnd (go children)
  | .or children => kleeneOr (go children)
where
  go : List (PredicateComp F Temporal) → List (Option Bool)
    | [] => []
    | c :: cs => evalPredicateCompWith env store datum c :: go cs

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `ConditionTest` with a pluggable environment. -/
def evalConditionTestWith [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (env : PredicateEnv F Temporal)
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    : ConditionTest F Temporal → Option Bool
  | .test predicate => evalPredicateCompWith env store datum predicate
  | .param name empty =>
    some (evalParameterPredicate store datum { param := name, empty := empty })

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `ConditionalValue` with a pluggable environment. -/
def evalConditionalValueWith [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (env : PredicateEnv F Temporal)
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (cv : ConditionalValue F Temporal) : Option Bool :=
  evalConditionTestWith env store datum cv.condition

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `RichChannelDef` with a pluggable environment.
Evaluates conditions in array order (first-match-wins). -/
def evalRichChannelDefWith [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (env : PredicateEnv F Temporal)
    (store : SelectionStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (rch : RichChannelDef F Temporal) : ChannelResult F Temporal :=
  match rch.condition with
  | none => .channel rch.base
  | some cvs =>
    match firstGuardMatch
      (fun cv => evalConditionalValueWith env store datum cv) cvs with
    | some (some cv) => .value cv.value
    | some none => .channel rch.base
    | none => .unknown

/-! ## Explicit parameter lookup

The existing `ParamStore.lookup` defaults missing names to
`.selection .empty`, making it impossible to distinguish "unknown
param" from "empty selection."  `ParamLookupResult` and
`ParamStore.lookupExplicit` make this distinction explicit. -/

/-- Result of looking up a parameter name in a `ParamStore`.

Distinguishes three outcomes that `ParamStore.lookup` (which defaults
unknown names to `.selection .empty`) conflates:
- `.unknown` — name not in the store at all
- `.variable value` — a variable (non-selection) parameter
- `.selection state` — a selection parameter (which may be `.empty`) -/
inductive ParamLookupResult (F : Type) (Temporal : Type) where
  | unknown
  | variable (value : Json.Scalar Json.Decimal)
  | selection (state : SelectionState F Temporal)
  deriving Repr

variable {F : Type} {Temporal : Type} in
/-- Look up a parameter with explicit result for missing names.
Unlike `ParamStore.lookup`, returns `.unknown` instead of defaulting
to `.selection .empty`. -/
def ParamStore.lookupExplicit :
    ParamStore F Temporal → String → ParamLookupResult F Temporal
  | [], _ => .unknown
  | (k, v) :: rest, name =>
    if k == name then
      match v with
      | .variable val => .variable val
      | .selection state => .selection state
    else ParamStore.lookupExplicit rest name

variable {F : Type} {Temporal : Type} in
/-- Evaluate a parameter condition with explicit unknown handling.

Unlike `evalParamCondition` (which defaults missing params to
`.selection .empty` and applies the empty policy), this returns
`none` for unknown parameter names, making the distinction visible.

- Unknown param → `none` (not `some pp.empty`)
- Variable param → `some (isTruthy value)`
- Selection param (empty) → `some pp.empty`
- Selection param (non-empty) → `some (matchesState datum state)` -/
def evalParamConditionExplicit [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (pstore : ParamStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (pp : ParameterPredicate) : Option Bool :=
  match ParamStore.lookupExplicit pstore pp.param with
  | .unknown => none
  | .variable value => some (isTruthy value)
  | .selection state =>
    some (if state.isEmpty then pp.empty else matchesState datum state)

/-! ## Earliest-success fold for ordered conditions

VL v5's conditional encoding evaluates conditions in array order
(first match wins).  `firstGuardMatch` is a reusable fold that
respects unknown (unresolved) guards: if an earlier guard returns
`none`, later branches are NOT examined.  This prevents silently
taking a later branch when an earlier guard contains an opaque
expression or unresolved selection.

`RichChannelDef.condition` from `Condition.Defs` is now
`Option (List (ConditionalValue ...))` — the array form with
first-match-wins semantics.  `firstGuardMatch` implements the
early-unknown-blocking fold used by `evalOrderedConditions`. -/

variable {α : Type} in
/-- Earliest-success fold over an ordered guard list.

Evaluates guards in order and returns the first element whose guard
evaluates to `some true`, or signals that all guards evaluated to
`some false` (fall through) or that an earlier guard was unresolved.

- `some (some a)` — first guard returned `some true`
- `some none` — all guards returned `some false` (fall through)
- `none` — an earlier guard returned `none` (unresolved); later
  elements are NOT examined

**Key invariant:** an unresolved guard stops evaluation.  This
prevents silently taking a later branch when an earlier guard cannot
be evaluated. -/
def firstGuardMatch (eval : α → Option Bool) : List α → Option (Option α)
  | [] => some none
  | a :: rest =>
    match eval a with
    | some true => some (some a)
    | some false => firstGuardMatch eval rest
    | none => none

/-! ## Unified runtime evaluation

Connects the existing pieces into a single runtime path:
- `RuntimeParam` / `RuntimeStore` for unit-keyed rich tuple stores
  with per-view resolution
- `resolvePointViews` / `resolveIntervalViews` for per-view boolean
  resolution (OR within view, AND/OR across views)
- Explicit unknown handling (unknown params → `none`)
- Variable truthiness via `isTruthy`
- Pluggable expression/field evaluation via `PredicateEnv`

The legacy evaluator (`evalPredicateLeaf`, `evalConditionTest`) is
retained unchanged.  The full evaluator (`evalPredicateLeafFull`,
`evalConditionTestFull`) extends it with per-view rich tuple matching
and explicit unknowns.

The wire AST types (`ConditionTest`, `ConditionalValue`, etc.) come
from `Condition.Defs` on the integration branch.  This module does
not fork the wire grammar; it adds runtime evaluation over those
types. -/

/-- Runtime parameter: variable binding or selection with per-view
rich tuple entries.  This is the unified parameter type that connects:
- Variable params → JS-style truthiness
- Point selections → per-view resolution with rich tuple matching
- Interval selections → per-view resolution with bound checking

Each element of the `views` list holds the entries for one view.
Multi-view resolution combines per-view boolean results. -/
inductive RuntimeParam (F : Type) (Temporal : Type) where
  /-- Variable parameter: evaluated by truthiness. -/
  | variable (value : Json.Scalar Json.Decimal)
  /-- Point selection with per-view rich tuples (supporting exact,
  member, and range entry types from `selectionTest.js`). -/
  | pointSelection
      (resolve : SelectionResolve := .union)
      (views : List (List (RichTuple F Temporal)) := [])
  /-- Interval selection with per-view bounds. -/
  | intervalSelection
      (resolve : SelectionResolve := .union)
      (views : List (List (IntervalBound F Temporal)) := [])
  deriving Repr

/-- Runtime parameter store: maps param names to unified
`RuntimeParam` values. -/
abbrev RuntimeStore (F : Type) (Temporal : Type) :=
  List (String × RuntimeParam F Temporal)

variable {F : Type} {Temporal : Type} in
/-- Look up a parameter.  Returns `none` for unknown names
(explicit unknown, not defaulted to empty). -/
def RuntimeStore.lookup :
    RuntimeStore F Temporal → String → Option (RuntimeParam F Temporal)
  | [], _ => none
  | (k, v) :: rest, name =>
    if k == name then some v else RuntimeStore.lookup rest name

/-! ### Per-view resolution -/

variable {F : Type} {Temporal : Type} in
/-- Multi-view resolution for point selections with rich tuple entries.

Per view: datum matches ANY rich tuple (OR entries per unit).
Across views: combine per-view booleans per resolve strategy.
- `.global` — first view only
- `.union` — OR across views
- `.intersect` — AND across views (empty views pass) -/
def resolvePointViews [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (resolve : SelectionResolve)
    (views : List (List (RichTuple F Temporal)))
    (datum : SelectionTuple F Temporal) : Bool :=
  match resolve, views with
  | _, [] => false
  | .global, v :: _ => matchesAnyRichTuple datum v
  | .union, vs => vs.any (matchesAnyRichTuple datum)
  | .intersect, vs => vs.all fun v =>
      v.isEmpty || matchesAnyRichTuple datum v

variable {F : Type} {Temporal : Type} in
/-- Multi-view resolution for interval selections with per-view bounds.

Per view: datum must be in ALL bounds for that view.
Across views: combine per-view booleans per resolve strategy.

This is the correct resolution for interval selections.  Unlike
`resolveMultiView` (which concatenates bound lists), this correctly
handles disjoint ranges under union: a datum in either view's range
matches; a datum in the gap does not. -/
def resolveIntervalViews [BEq F] [CellValueOrd Temporal]
    (resolve : SelectionResolve)
    (views : List (List (IntervalBound F Temporal)))
    (datum : SelectionTuple F Temporal) : Bool :=
  match resolve, views with
  | _, [] => false
  | .global, v :: _ => inAllBounds datum v
  | .union, vs => vs.any (inAllBounds datum)
  | .intersect, vs => vs.all fun v =>
      v.isEmpty || inAllBounds datum v

/-! ### Unified evaluation path -/

variable {F : Type} {Temporal : Type} in
/-- Evaluate a parameter predicate through the unified runtime path.

Connects: explicit unknown handling, variable truthiness, per-view
resolution with rich tuple entries, and declared empty policy.

- Unknown param → `none`
- Variable param → `some (isTruthy value)`
- Selection param (all views empty) → `some pp.empty`
- Selection param (non-empty) → `some (resolvePointViews/IntervalViews ...)`

The global active-view/replacement semantics are captured by
`.global` resolve: only the first view's state is examined,
modeling a single shared store that is replaced on each interaction. -/
def evalRuntimePredicate [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (rstore : RuntimeStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (pp : ParameterPredicate) : Option Bool :=
  match RuntimeStore.lookup rstore pp.param with
  | none => none
  | some (.variable value) => some (isTruthy value)
  | some (.pointSelection resolve views) =>
    if views.all List.isEmpty then some pp.empty
    else some (resolvePointViews resolve views datum)
  | some (.intervalSelection resolve views) =>
    if views.all List.isEmpty then some pp.empty
    else some (resolveIntervalViews resolve views datum)

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `Predicate` leaf through the full runtime path.
- `.selection pp` — `evalRuntimePredicate` (explicit unknowns, per-view)
- `.expr s` — delegated to `env.evalExpr`
- field/temporal — delegated to `env.evalFieldPred`

**Legacy specialization:** with `PredicateEnv.opaque`, non-selection
predicates return `none` (identical to `evalPredicateLeaf`).
Selection predicates use `evalRuntimePredicate` instead of
`evalParameterPredicate`, adding explicit unknown handling and
per-view rich tuple resolution. -/
def evalPredicateLeafFull [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (env : PredicateEnv F Temporal)
    (rstore : RuntimeStore F Temporal)
    (datum : SelectionTuple F Temporal)
    : Predicate F Temporal → Option Bool
  | .selection pp => evalRuntimePredicate rstore datum pp
  | .expr s => env.evalExpr s
  | .fieldEqual f v => env.evalFieldPred (.fieldEqual f v) datum
  | .fieldOneOf f vs => env.evalFieldPred (.fieldOneOf f vs) datum
  | .fieldRange f mn mx => env.evalFieldPred (.fieldRange f mn mx) datum
  | .fieldGt f v => env.evalFieldPred (.fieldGt f v) datum
  | .fieldLt f v => env.evalFieldPred (.fieldLt f v) datum
  | .fieldGte f v => env.evalFieldPred (.fieldGte f v) datum
  | .fieldLte f v => env.evalFieldPred (.fieldLte f v) datum
  | .fieldValid f => env.evalFieldPred (.fieldValid f) datum
  | .temporal f v => env.evalFieldPred (.temporal f v) datum

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `PredicateComp` through the full runtime path, using
Kleene three-valued logic.  Structural recursion via `where` helper. -/
def evalPredicateCompFull [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (env : PredicateEnv F Temporal)
    (rstore : RuntimeStore F Temporal)
    (datum : SelectionTuple F Temporal)
    : PredicateComp F Temporal → Option Bool
  | .leaf p => evalPredicateLeafFull env rstore datum p
  | .not inner => (evalPredicateCompFull env rstore datum inner).map (!·)
  | .and children => kleeneAnd (go children)
  | .or children => kleeneOr (go children)
where
  go : List (PredicateComp F Temporal) → List (Option Bool)
    | [] => []
    | c :: cs => evalPredicateCompFull env rstore datum c :: go cs

variable {F : Type} {Temporal : Type} in
/-- Evaluate a `ConditionTest` through the full runtime path.

For `.param`: delegates to `evalRuntimePredicate` (explicit unknowns).
For `.test`: delegates to `evalPredicateCompFull`. -/
def evalConditionTestFull [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (env : PredicateEnv F Temporal)
    (rstore : RuntimeStore F Temporal)
    (datum : SelectionTuple F Temporal)
    : ConditionTest F Temporal → Option Bool
  | .test predicate => evalPredicateCompFull env rstore datum predicate
  | .param name empty =>
    evalRuntimePredicate rstore datum { param := name, empty := empty }

variable {F : Type} {Temporal : Type} in
/-- Evaluate an ordered list of conditional values, returning the
first matching value or falling through to the base channel.

Uses `firstGuardMatch` to enforce that an unresolved earlier condition
prevents taking a later branch.

Returns:
- `.value v` — first condition was `true`, use its value
- `.channel ch` — all conditions were `false`, use base
- `.unknown` — an earlier condition was unresolved

The `RichChannelDef.condition` field is now
`Option (List (ConditionalValue ...))`, and `evalRichChannelDef` /
`evalRichChannelDefWith` delegate to `firstGuardMatch` over the list. -/
def evalOrderedConditions [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (env : PredicateEnv F Temporal)
    (rstore : RuntimeStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (conditions : List (ConditionalValue F Temporal))
    (base : ChannelDef F Temporal) : ChannelResult F Temporal :=
  match firstGuardMatch
    (fun cv => evalConditionTestFull env rstore datum cv.condition)
    conditions with
  | some (some cv) => .value cv.value
  | some none => .channel base
  | none => .unknown

/-! ### Legacy store embedding -/

variable {F : Type} {Temporal : Type} in
/-- Embed a legacy `SelectionStore` into a `RuntimeStore`.
Each `.points` state becomes a single-view point selection with exact
entries.  `.intervals` states become single-view interval selections.
`.empty` becomes a point selection with no views.

This embedding allows testing the full evaluator against legacy stores
to verify backward compatibility. -/
def RuntimeStore.ofSelectionStore :
    SelectionStore F Temporal → RuntimeStore F Temporal
  | [] => []
  | (name, state) :: rest =>
    let param := match state with
      | .empty => RuntimeParam.pointSelection .union []
      | .points tuples =>
        RuntimeParam.pointSelection .union [tuples.map fun t =>
          t.map fun (f, v) => (f, TupleEntry.exact v)]
      | .intervals bounds =>
        RuntimeParam.intervalSelection .union [bounds]
    (name, param) :: RuntimeStore.ofSelectionStore rest

end Silmaril.Formats.VegaLite.Selection.Runtime
