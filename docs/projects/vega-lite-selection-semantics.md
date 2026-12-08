# Vega-Lite Selection Semantics

Branch: `otto/vega-lite-selection-semantics`
Base: `feat/vega-lite-rich-events` at `7835467b33`
Status: draft (do not merge)

## Scope

Executable runtime semantics for Vega-Lite v5.21.0 selections, operating
directly on the rich AST types from the integration branch (`Selection.Defs`,
`Condition.Defs`, `Event.Defs`).

### Covered

| Feature | Module | Notes |
|---|---|---|
| Point selection state (tuples) | `Runtime/Defs` | `SelectionState.points` |
| Interval selection state (bounds) | `Runtime/Defs` | `IntervalBound` with `RangeKind`, `CellValueOrd` |
| Binned range entries in point tuples | `Runtime/Defs` | `TupleEntry` (`.exact` / `.range`), `RichTuple`, `richTupleMatches` |
| Four range inclusion kinds | `Runtime/Defs` | `RangeKind`: incInc, incExc, excExc, excInc (matches Vega `R`/`R-RE`/`R-E`/`R-LE`) |
| Point matching (subset, toggle) | `Runtime/Defs` | `tupleMatches`, `hasTuple`, `removeTuple` |
| Interval matching (bound checking) | `Runtime/Defs` | `inBound` with `RangeKind`, `inAllBounds` |
| Parameter predicate evaluation | `Runtime/Defs` | `evalParameterPredicate` with per-condition empty policy |
| Variable parameter truthiness | `Runtime/Defs` | `ParamValue`, `ParamStore`, `isTruthy`, `evalParamCondition` |
| Compound predicates (and/or/not) | `Runtime/Defs` | `evalPredicateComp` with Kleene three-valued logic |
| `ConditionTest` evaluation | `Runtime/Defs` | `.test` and `.param` variants |
| Small-step transitions | `Runtime/Defs` | `step`: indicate, toggle, brush, clear |
| Trace execution | `Runtime/Defs` | `runTrace`, `runTraceEmpty` |
| Multi-view resolution (store-level) | `Runtime/Defs` | `resolveMultiView`: global/union (deprecated for intersect) |
| Multi-view resolution (predicate-level) | `Runtime/Defs` | `resolveMatch`: correct for all strategies |
| Conditional encoding evaluation | `Runtime/Defs` | `evalRichChannelDef`, `evalConditionalValue` |
| Store/state lemmas | `Runtime/Thms` | emptiness, lookup, update |
| Evaluation determinacy | `Runtime/Thms` | `.param` and `.selection` always return `some` |
| Empty-policy interaction | `Runtime/Thms` | `empty=true` passes, `empty=false` fails on empty store |
| Double negation | `Runtime/Thms` | `not (not sel)` = `sel` for selection predicates |
| 17 checked examples | `Runtime/Thms` | Original 8 + 3 resolveMatch intersection + 3 binned range + 5 truthiness + 3 RangeKind variations |

### Upstream audit findings (cross-checked with Vega v5.30.0 / VL 5.21.0)

| # | Fixture | Status | Severity | Action |
|---|---|---|---|---|
| 1 | Point exact vs bin range | **Fixed** | SIGNIFICANT | Added `TupleEntry`, `RichTuple`, `richTupleMatches` |
| 2 | Interval incl/excl edges | **Fixed** | SIGNIFICANT | Added `RangeKind` (4 variants), updated `inBound` and `IntervalBound` |
| 3 | Union-within/intersect-across | **Fixed** | SIGNIFICANT | Added `resolveMatch` (predicate-level); deprecated `resolveMultiView` for `.intersect` |
| 4 | Empty policy per-condition | **Correct** | — | Already per-condition with default `true` |
| 5 | Variable params truthiness | **Fixed** | SIGNIFICANT | Added `ParamValue`, `isTruthy`, `evalParamCondition` |
| 6 | Conditional arrays first-match | **Documented** | MODERATE | Needs `List (ConditionalValue ...)` in `Condition.Defs` (integrator) |
| 7 | Wire types per channel | **Documented** | LOW | Schema-level; better in AST/JSON layer (integrator) |

### Explicitly not modeled

- DOM event propagation, capture/bubble phases
- Vega expression evaluation (predicates with `.expr` return `none`)
- Field predicate evaluation against JSON scalars (returned as `none`)
- Scale-dependent coordinate mapping for interval selections
- Browser layout / visual nearest-datum computation
- Event stream dispatch (the connection to `Event.Stream` is intentional but
  left to a concrete dispatch layer)

### Requires integrator coordination

1. **Conditional output arrays (first-match-wins).**
   VL v5 allows an array of conditions on a channel def; first matching
   branch wins. Our `RichChannelDef` from `Condition.Defs` supports only
   a single condition (`Option (ConditionalValue ...)`).
   **Requires** changing `Condition.Defs.RichChannelDef.condition` to
   `Option (List (ConditionalValue ...))`.

2. **Wire types depend on channel.**
   VL v5 conditional values are typed per channel (color → string,
   opacity → number, etc.). Our `ConditionalValue.value : Json.Scalar Decimal`
   covers only constant scalars with no channel-type validation.
   Also missing: field references and datum references in conditional forms.
   **Requires** enriching `ConditionalValue` in `Condition.Defs`.

3. **Interval union/intersect store operations.**
   `resolveMultiView` for intervals concatenates bound lists. Upstream Vega
   computes per-field bounding ranges (union: `[min(lo), max(hi)]`) or
   overlapping ranges (intersect: `[max(lo), min(hi)]`). Task goals
   `resolveIntervalUnionPerField` and `resolveIntervalIntersectPerField`
   are stated in `Thms.lean`.

4. **Two-phase resolution (intra-unit union, then inter-unit resolve).**
   Vega's `selectionResolve.js` groups entries by unit (view) first, then
   resolves across units. Our `resolveMatch` is correct for the inter-unit
   phase; the intra-unit grouping depends on the view-level store structure.

## Module layout

```
Silmaril/Formats/VegaLite/
  Selection/
    Defs.lean          -- integration branch: rich AST (Parameter, SelectionConfig, ...)
    Thms.lean          -- integration branch: structural properties
    Runtime/
      Defs.lean        -- NEW: state, matching, evaluation, step, conditional
      Thms.lean        -- NEW: lemmas, 6 Task goals, 17 checked examples
  Condition/
    Defs.lean          -- integration branch: ConditionTest, PredicateComp, ...
  Event/
    Defs.lean          -- integration branch: Stream, StreamOrDisabled (with our fix)
```

## Design decisions

1. **Zero parallel types.** Runtime modules directly import and use the
   integration branch's AST types. No type bridges needed.

2. **Abstract event inputs.** `SelectionInput` describes semantic effects
   (indicate, toggle, brush, clear) without importing the concrete `Event.Stream`
   grammar. A dispatch layer maps stream triggers to these inputs.

3. **Pluggable temporal ordering.** `CellValueOrd` typeclass abstracts over
   value comparison for interval bound checking. The `Unit` instance covers
   numeric ordering for checked examples; a real `Temporal` instance plugs in
   datetime comparison.

4. **Kleene three-valued logic.** Predicate evaluation returns `Option Bool`
   to handle opaque Vega expressions and field predicates gracefully. Boolean
   connectives short-circuit correctly under three-valued semantics.

5. **Task-namespaced open goals.** Six properties: 4 step-function lemmas +
   2 interval resolution operations.

6. **Predicate-level resolution.** `resolveMatch` correctly resolves multi-view
   selections at the boolean predicate level (datum matches in each view
   independently, results combined). The old `resolveMultiView` store combiner
   is retained for `.global`/`.union` but deprecated for `.intersect`.

7. **Variable vs. selection params.** `ParamValue` distinguishes the two VL v5
   param kinds. `isTruthy` implements JS-style truthiness for variable params.
   `evalParamCondition` dispatches correctly between truthiness and selection
   membership.

## Commits

| SHA | Description |
|---|---|
| `73c369c3e8` | Fix nested-inductive default parameter bug in Event/Defs.lean; fix `autoImplicit = false` in Selection/Defs.lean |
| `4301c4c2c8` | Add Selection/Runtime/Defs.lean and Selection/Runtime/Thms.lean (initial) |
| `7c20b55428` | Add docs note |
| (pending) | Upstream audit: `RangeKind`, `TupleEntry`, `resolveMatch`, `ParamValue`/`isTruthy`, 9 new checked examples |

## Build verification

```
lake build Silmaril.Formats.VegaLite.Selection.Runtime.Thms --wfail
# Build completed successfully (1103 jobs).
```

All touched modules (Event/Defs, Selection/Defs, Selection/Thms,
Selection/Runtime/Defs, Selection/Runtime/Thms) build clean.

Note: `Temporal/Defs.lean` has a pre-existing unsolved-goal error in the
integration branch; this is outside our scope and not caused by our changes.

## Upstream references

- Vega-Lite v5.21.0 selection semantics: <https://vega.github.io/vega-lite/docs/selection.html>
- Vega v5.30.0 selection store: <https://vega.github.io/vega/docs/selections/#stores>
- Vega `selectionTest.js`: entry types `E`, `R`, `R-RE`, `R-E`, `R-LE`
- Vega `selectionResolve.js`: two-phase resolution, `E_union`/`E_intersect`, `R_union`/`R_intersect`
- VL `compile/selection/project.ts`: binned field → `R-RE` entry type
- VL `compile/selection/parse.ts`: variable param fallback to `!!param` truthiness
- VL `compile/condition.ts`: conditional array → Vega production rules (first-match-wins)
- Integration draft PR: #9769 on `feat/vega-lite-rich-events`
