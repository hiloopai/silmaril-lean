module

public import Silmaril.Formats.VegaLite.Selection.Runtime.Defs

/-! # Selection keyed transitions: per-unit state management

Provides explicit unit-keyed state transitions that feed into the
existing `evalRuntimePredicate` from `Selection.Runtime.Defs`.

## Design

The existing `RuntimeStore` has per-view structure via `RuntimeParam`
(views are position-indexed lists).  `KeyedRuntimeStore` extends this
with named unit keys: each view is tagged with a `UnitId`, enabling
explicit transitions per unit.

The projection `KeyedRuntimeStore.toRuntimeStore` strips the unit keys,
producing a `RuntimeStore` consumable by `evalRuntimePredicate`.

## Transitions

`keyedStep` handles:
- **indicate** — replace point tuples (global: replace ALL views)
- **toggle** — per-unit toggle (same logic for all resolve strategies;
  unit key removed when last tuple deleted)
- **brush** — replace interval bounds (global: replace ALL views)
- **clearUnit** — remove a specific unit's view entirely (explicit
  keyed API, not the compiled clear)
- **clearAll** — remove all views for a selection (compiled global
  clear, `modify(store, _, true)`)

## Global semantics

Vega-Lite v5.21.0 `assemble.ts` compiles `.global` indicate/brush
to `modify(store, tuple, true)` — the `true` removes ALL entries
before adding the new one.  Scoped selections use `remove` with a
unit predicate.

**Toggle is per-unit for all resolve strategies.**  Vega 5.30.0
`modify.js` `removePredicate(props)` returns `equalObject(props, _)`,
iterating every key in `props` including the compiled `_vgsid_`/unit
tag.  So `toggle(tpl_A)` removes only the matching A entry, even when
B has the same field values.  The keyed model preserves this by keeping
per-unit views and toggling only within the specified unit.

## Projection (`toRuntimeStore`)

For `.global` resolve, `toRuntimeParam` flattens all views into a
single union view.  Since `resolvePointViews .global` /
`resolveIntervalViews .global` only examine position 0, this ensures
the predicate sees all tuples in the flattened store.  For scoped
resolve (`.union`, `.intersect`), views are projected in order.

After `.global` indicate/brush (which replace all views), there is
typically one view.  After `.global` toggle, there may be multiple
views (one per unit that has been toggled into).  The flatten in
`toRuntimeParam` merges them for predicate evaluation.

## Empty unit removal

When toggle removes the last tuple from a unit, or clearUnit /
clearAll fires, the unit key is removed from the view list (not
preserved as empty).  Empty units should not participate in resolve
evaluation: an empty view in intersect would pass vacuously,
incorrectly weakening the predicate.

## Structural invariant

Duplicate unit keys do not arise from `keyedStep`.  Empty views
(units with no tuples) do not persist: toggle removes the key when
the last tuple is deleted, clearUnit removes the key, and clearAll
clears the entire view list.

## Agreement

For single-unit stores, `keyedStep` projected through `toRuntimeStore`
produces evaluation results (via `evalRuntimePredicate`) consistent with
the existing `step` projected through `RuntimeStore.ofSelectionStore`.
Concrete agreement is verified by checked examples in
`Examples.KeyedTransitions`.

## Explicit non-claims

This module does not:
- Modify `Selection.Runtime.Defs` internals
- Replace the existing `step` / `runTrace` semantics
- Model event dispatch (DOM → `KeyedInput`)
- Enforce selection type consistency per parameter (mismatched inputs
  produce no-ops)
- Validate that selections declared as point/interval receive only
  the matching event kind
- Model brush UI geometry (drag → interval bounds)

## Upstream reference

Vega-Lite v5.21.0 `assemble.ts`: global indicate/brush emit
`modify(store, tuple, true)` (replace all); scoped emit `remove {unit}`.
Vega-Lite v5.21.0 `toggle.ts`: null removal + unit-tagged tuple.
Vega 5.30.0 `modify.js`: `removePredicate(props)` returns
`equalObject(props, _)` iterating every key including the unit tag;
toggle on A removes only A's entry.
Vega `selectionResolve.js`: per-view boolean resolution for predicate
tests is distinct from the aggregate signal for brush/mark rendering.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Selection.Runtime.Keyed

open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Data
open Silmaril.Formats.VegaLite.Condition
open Silmaril.Formats.VegaLite.Selection
open Silmaril.Formats.VegaLite.Selection.Runtime

/-- A unit/view identifier (string name matching VL view names). -/
abbrev UnitId := String

/-! ## View list operations

Association-list helpers for managing per-unit views.  These are generic
over the value type to work for both point tuples and interval bounds. -/

variable {α : Type} in
/-- Look up a unit's data in a view list. -/
def viewLookup : List (UnitId × α) → UnitId → Option α
  | [], _ => none
  | (k, v) :: rest, id => if k == id then some v else viewLookup rest id

variable {α : Type} in
/-- Update or insert a unit's data in a view list.
Preserves position of existing entries. -/
def viewUpdate : List (UnitId × α) → UnitId → α → List (UnitId × α)
  | [], id, v => [(id, v)]
  | (k, old) :: rest, id, v =>
    if k == id then (id, v) :: rest
    else (k, old) :: viewUpdate rest id v

variable {α : Type} in
/-- Remove a unit from a view list. -/
def viewRemove : List (UnitId × α) → UnitId → List (UnitId × α)
  | [], _ => []
  | (k, v) :: rest, id =>
    if k == id then rest
    else (k, v) :: viewRemove rest id

variable {α : Type} in
/-- Update a unit's data with resolve-aware placement:
- `.global` → **replace ALL views** with the single new entry.
  This matches VL v5.21.0 `assemble.ts` global which emits
  `modify(store, tuple, true)` — the `true` removes all entries
  before adding the new one.  Stale data from other units is
  discarded, not hidden behind the active view.
- `.union` / `.intersect` → preserves position (scoped) -/
def viewUpdateForResolve (resolve : SelectionResolve)
    (views : List (UnitId × α)) (id : UnitId) (v : α)
    : List (UnitId × α) :=
  match resolve with
  | .global => [(id, v)]
  | .union => viewUpdate views id v
  | .intersect => viewUpdate views id v

/-! ## Keyed parameter types -/

/-- A keyed point selection parameter: maps unit IDs to their
per-unit rich tuples, with an explicit resolve strategy.

Each entry in `views` is a named unit with its rich tuple store.
The `resolve` strategy determines how per-unit boolean results
combine in `resolvePointViews`. -/
structure KeyedPointParam (F : Type) (Temporal : Type) where
  /-- Multi-view resolution strategy (`.union` default). -/
  resolve : SelectionResolve := .union
  /-- Per-unit rich tuples.  Each element is `(unitId, tuples)`. -/
  views : List (UnitId × List (RichTuple F Temporal)) := []

/-- A keyed interval selection parameter: maps unit IDs to their
per-unit interval bounds, with an explicit resolve strategy. -/
structure KeyedIntervalParam (F : Type) (Temporal : Type) where
  /-- Multi-view resolution strategy (`.union` default). -/
  resolve : SelectionResolve := .union
  /-- Per-unit interval bounds.  Each element is `(unitId, bounds)`. -/
  views : List (UnitId × List (IntervalBound F Temporal)) := []

/-- A keyed runtime parameter: variable, point selection, or interval
selection — with named unit keys on the selection views. -/
inductive KeyedRuntimeParam (F : Type) (Temporal : Type) where
  /-- Variable parameter: evaluated by truthiness. -/
  | variable (value : Json.Scalar Json.Decimal)
  /-- Point selection with per-unit rich tuples. -/
  | point (param : KeyedPointParam F Temporal)
  /-- Interval selection with per-unit interval bounds. -/
  | interval (param : KeyedIntervalParam F Temporal)

/-- Keyed runtime store: maps param names to keyed runtime params. -/
abbrev KeyedRuntimeStore (F : Type) (Temporal : Type) :=
  List (String × KeyedRuntimeParam F Temporal)

/-! ## Store operations -/

variable {F Temporal : Type} in
/-- Look up a parameter.  Returns `none` for unknown names. -/
def KeyedRuntimeStore.lookup :
    KeyedRuntimeStore F Temporal → String →
    Option (KeyedRuntimeParam F Temporal)
  | [], _ => none
  | (k, v) :: rest, name =>
    if k == name then some v else KeyedRuntimeStore.lookup rest name

variable {F Temporal : Type} in
/-- Update or insert a parameter. -/
def KeyedRuntimeStore.update :
    KeyedRuntimeStore F Temporal → String →
    KeyedRuntimeParam F Temporal → KeyedRuntimeStore F Temporal
  | [], name, param => [(name, param)]
  | (k, v) :: rest, name, param =>
    if k == name then (name, param) :: rest
    else (k, v) :: KeyedRuntimeStore.update rest name param

/-! ## Projection to RuntimeStore

Strips unit keys to produce a `RuntimeStore` consumable by
`evalRuntimePredicate` and the full unified runtime path. -/

variable {F Temporal : Type} in
/-- Project a keyed point param to a `RuntimeParam` by stripping
unit keys.

For `.global`: flattens all views into a single union view.
`resolvePointViews .global` only examines position 0, so flattening
ensures the predicate sees all tuples.  After well-formed `.global`
transitions (which replace all views), there is at most one view,
making the flatten a no-op.

For `.union` / `.intersect`: preserves view order. -/
def KeyedPointParam.toRuntimeParam (p : KeyedPointParam F Temporal)
    : RuntimeParam F Temporal :=
  match p.resolve with
  | .global => .pointSelection .global [p.views.flatMap (·.2)]
  | _ => .pointSelection p.resolve (p.views.map (·.2))

variable {F Temporal : Type} in
/-- Project a keyed interval param to a `RuntimeParam`.

For `.global`: flattens all views into a single union view.
For `.union` / `.intersect`: preserves view order. -/
def KeyedIntervalParam.toRuntimeParam (p : KeyedIntervalParam F Temporal)
    : RuntimeParam F Temporal :=
  match p.resolve with
  | .global => .intervalSelection .global [p.views.flatMap (·.2)]
  | _ => .intervalSelection p.resolve (p.views.map (·.2))

variable {F Temporal : Type} in
/-- Project a keyed runtime param to a `RuntimeParam`. -/
def KeyedRuntimeParam.toRuntimeParam :
    KeyedRuntimeParam F Temporal → RuntimeParam F Temporal
  | .variable v => .variable v
  | .point p => p.toRuntimeParam
  | .interval p => p.toRuntimeParam

variable {F Temporal : Type} in
/-- Project a keyed runtime store to a `RuntimeStore`, stripping
all unit keys.  The resulting store is directly consumable by
`evalRuntimePredicate` and the full unified runtime path. -/
def KeyedRuntimeStore.toRuntimeStore :
    KeyedRuntimeStore F Temporal → RuntimeStore F Temporal
  | [] => []
  | (name, param) :: rest =>
    (name, param.toRuntimeParam) :: toRuntimeStore rest

/-! ## Rich tuple toggle helpers

The existing `hasTuple` / `removeTuple` work on `SelectionTuple`
(scalar equality).  These variants work on `RichTuple` using
structural `BEq` derived from `DecidableEq`. -/

variable {F Temporal : Type} [BEq F] [DecidableEq Temporal] in
/-- Is a rich tuple structurally present in the list? -/
def hasRichTuple
    (tuples : List (RichTuple F Temporal))
    (target : RichTuple F Temporal) : Bool :=
  tuples.any (· == target)

variable {F Temporal : Type} [BEq F] [DecidableEq Temporal] in
/-- Remove a rich tuple (by structural equality) from a list. -/
def removeRichTuple
    (tuples : List (RichTuple F Temporal))
    (target : RichTuple F Temporal) : List (RichTuple F Temporal) :=
  tuples.filter (· != target)

/-! ## Keyed input events -/

/-- Abstract selection input events tagged with a unit/view key.

Extends `SelectionInput` from `Runtime.Defs` with:
- Unit keys for multi-view transitions
- Rich tuple support (all three `TupleEntry` types)
- `clearUnit` / `clearAll` distinction for shared vs per-unit clear
- Type-safe: point inputs on interval params (and vice versa) are no-ops -/
inductive KeyedInput (F : Type) (Temporal : Type) where
  /-- Point indicate on a specific unit (replaces existing tuples). -/
  | indicate (selName : String) (unit : UnitId)
      (tuple : RichTuple F Temporal)
  /-- Toggle a rich tuple on a specific unit (add or remove). -/
  | toggle (selName : String) (unit : UnitId)
      (tuple : RichTuple F Temporal)
  /-- Interval brush on a specific unit (replaces bounds). -/
  | brush (selName : String) (unit : UnitId)
      (bounds : List (IntervalBound F Temporal))
  /-- Clear a specific unit's view entirely (removes the unit key).
  Explicit keyed API; not the compiled global clear. -/
  | clearUnit (selName : String) (unit : UnitId)
  /-- Clear all units for a selection (compiled global clear).
  Removes all view entries; the view list becomes empty. -/
  | clearAll (selName : String)

/-! ## Transition function -/

variable {F Temporal : Type} [BEq F] [DecidableEq Temporal] in
/-- Deterministic keyed transition function.

Given the current keyed store and an input event, produce the next
keyed store.  Projects through `toRuntimeStore` to feed
`evalRuntimePredicate`.

### Transition rules

- **indicate** — replace the unit's tuples with a singleton `[tuple]`
- **toggle** — if the tuple is structurally present, remove it;
  otherwise append it
- **brush** — replace the unit's interval bounds
- **clearUnit** — set the unit's data to `[]` (preserving the unit)
- **clearAll** — set all units' data to `[]`

### Type safety

Point inputs (indicate, toggle) on interval params and brush inputs on
point params are no-ops: the existing param is preserved unchanged.

### Global semantics

For `.global` resolve, indicate/brush replace ALL views with a single
new entry — matching VL v5.21.0 `assemble.ts` `modify(store, tuple, true)`.
Stale data from other units is discarded, not hidden.

**Toggle is per-unit for all resolve strategies**, including `.global`.
Vega 5.30.0 `modify.js` `removePredicate(props)` matches all keys
including the unit tag, so `toggle(tpl_A)` removes only A's entry,
even when B has the same values.  `toRuntimeParam` flattens all views
for `.global` predicate evaluation.

### Empty unit removal

When toggle removes the last tuple from a unit, the unit key is
removed from the view list (not preserved as empty).  `clearUnit`
removes the unit key entirely.  `clearAll` clears the view list.
Empty views do not persist in well-formed keyed stores.

### New param creation

When the selection name is not in the store, a new param is created:
- indicate/toggle → point param with `.union` resolve
- brush → interval param with `.union` resolve

Callers should pre-populate the store with the correct resolve strategy
from the selection parameter declaration. -/
def keyedStep
    (store : KeyedRuntimeStore F Temporal)
    (input : KeyedInput F Temporal) : KeyedRuntimeStore F Temporal :=
  match input with
  | .indicate selName unit tuple =>
    match store.lookup selName with
    | some (.point p) =>
      let newViews := viewUpdateForResolve p.resolve p.views unit [tuple]
      store.update selName (.point { p with views := newViews })
    | none =>
      store.update selName (.point { views := [(unit, [tuple])] })
    | _ => store  -- type mismatch: no-op
  | .toggle selName unit tuple =>
    match store.lookup selName with
    | some (.point p) =>
      -- Per-unit toggle for ALL resolve strategies (including .global).
      -- Compiled removePredicate matches all keys including the unit
      -- tag, so toggle on A removes only A's entry even when B has
      -- the same values.  toRuntimeParam flattens for .global eval.
      let currentTuples := (viewLookup p.views unit).getD []
      let newTuples :=
        if hasRichTuple currentTuples tuple
        then removeRichTuple currentTuples tuple
        else currentTuples ++ [tuple]
      -- Remove unit key when last tuple deleted; empty views
      -- should not persist in well-formed keyed stores.
      let newViews :=
        if newTuples.isEmpty then viewRemove p.views unit
        else viewUpdate p.views unit newTuples
      store.update selName (.point { p with views := newViews })
    | none =>
      store.update selName (.point { views := [(unit, [tuple])] })
    | _ => store
  | .brush selName unit bounds =>
    match store.lookup selName with
    | some (.interval p) =>
      let newViews := viewUpdateForResolve p.resolve p.views unit bounds
      store.update selName (.interval { p with views := newViews })
    | none =>
      store.update selName (.interval { views := [(unit, bounds)] })
    | _ => store
  | .clearUnit selName unit =>
    match store.lookup selName with
    | some (.point p) =>
      -- Remove unit key entirely; empty views do not persist.
      store.update selName
        (.point { p with views := viewRemove p.views unit })
    | some (.interval p) =>
      store.update selName
        (.interval { p with views := viewRemove p.views unit })
    | _ => store
  | .clearAll selName =>
    -- Compiled global clear: modify(store, _, true) removes all.
    -- Clear entire view list; empty views do not persist.
    match store.lookup selName with
    | some (.point p) =>
      store.update selName (.point { p with views := [] })
    | some (.interval p) =>
      store.update selName (.interval { p with views := [] })
    | _ => store

/-! ## Trace execution -/

/-- A trace of keyed selection inputs. -/
abbrev KeyedTrace (F : Type) (Temporal : Type) :=
  List (KeyedInput F Temporal)

variable {F Temporal : Type} [BEq F] [DecidableEq Temporal] in
/-- Execute a keyed trace from a given initial store. -/
def keyedRunTrace
    (trace : KeyedTrace F Temporal)
    (store : KeyedRuntimeStore F Temporal) : KeyedRuntimeStore F Temporal :=
  trace.foldl keyedStep store

variable {F Temporal : Type} [BEq F] [DecidableEq Temporal] in
/-- Execute a keyed trace from an empty store. -/
def keyedRunTraceEmpty
    (trace : KeyedTrace F Temporal) : KeyedRuntimeStore F Temporal :=
  keyedRunTrace trace []

/-! ## Evaluation through projection

The standard evaluation path is:
1. Build a `KeyedRuntimeStore` via `keyedStep` / `keyedRunTrace`
2. Project to `RuntimeStore` via `toRuntimeStore`
3. Evaluate via `evalRuntimePredicate` / `evalConditionTestFull` -/

variable {F Temporal : Type} [BEq F] [DecidableEq Temporal]
    [CellValueOrd Temporal] in
/-- Evaluate a parameter predicate against a keyed store by projecting
to a `RuntimeStore` and delegating to `evalRuntimePredicate`. -/
def evalKeyedPredicate
    (kstore : KeyedRuntimeStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (pp : ParameterPredicate) : Option Bool :=
  evalRuntimePredicate kstore.toRuntimeStore datum pp

variable {F Temporal : Type} [BEq F] [DecidableEq Temporal]
    [CellValueOrd Temporal] in
/-- Evaluate a condition test against a keyed store by projecting
to a `RuntimeStore` and delegating to `evalConditionTestFull`. -/
def evalKeyedConditionTest
    (env : PredicateEnv F Temporal)
    (kstore : KeyedRuntimeStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (ct : ConditionTest F Temporal) : Option Bool :=
  evalConditionTestFull env kstore.toRuntimeStore datum ct

end Silmaril.Formats.VegaLite.Selection.Runtime.Keyed
