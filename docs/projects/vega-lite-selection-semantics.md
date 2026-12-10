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
| Pluggable predicate evaluator | `Runtime/Defs` | `PredicateEnv`, `evalPredicateLeafWith`, `evalPredicateCompWith`, `evalConditionTestWith`, `evalConditionalValueWith`, `evalRichChannelDefWith` |
| Explicit unknown/variable outcomes | `Runtime/Defs` | `ParamLookupResult`, `ParamStore.lookupExplicit`, `evalParamConditionExplicit` |
| Earliest-success fold | `Runtime/Defs` | `firstGuardMatch`: reusable ordered-condition evaluator with Kleene unknown blocking |
| Unified runtime evaluation | `Runtime/Defs` | `RuntimeParam`/`RuntimeStore` → `resolvePointViews`/`resolveIntervalViews` → `evalRuntimePredicate` → `evalConditionTestFull` |
| Ordered conditions | `Runtime/Defs` | `evalOrderedConditions`: first-match-wins with early-unknown blocking, using `List (ConditionalValue ...)` |
| Legacy store embedding | `Runtime/Defs` | `RuntimeStore.ofSelectionStore`: embed `SelectionStore` into `RuntimeStore` for backward compatibility |
| Store/state lemmas | `Runtime/Thms` | emptiness, lookup, update |
| Evaluation determinacy | `Runtime/Thms` | `.param` and `.selection` always return `some` |
| Empty-policy interaction | `Runtime/Thms` | `empty=true` passes, `empty=false` fails on empty store |
| Double negation | `Runtime/Thms` | `not (not sel)` = `sel` for selection predicates |
| Opaque specialization | `Runtime/Thms` | `evalPredicateLeafWith_opaque`: `.opaque` env = base evaluator |
| 54 checked examples | `Runtime/Thms` | 39 prior + 11 unit A/B intersect + disjoint ranges union + empty/unknown + variable truthiness + global active view + legacy agreement + firstGuardMatch + ordered conditions + expr env |

### Upstream audit findings (cross-checked with Vega v5.30.0 / VL 5.21.0)

| # | Fixture | Status | Severity | Action |
|---|---|---|---|---|
| 1 | Point E: exact + array membership | **Fixed** | SIGNIFICANT | Added `TupleEntry` (`.exact`/`.member`/`.range`), `RichTuple`, `richTupleMatches` |
| 2 | Interval incl/excl edges | **Fixed** | SIGNIFICANT | Added `RangeKind` (4 variants: R/R-RE/R-E/R-LE), updated `inBound` and `IntervalBound` |
| 3 | OR entries per unit, AND units | **Fixed** | SIGNIFICANT | Added `resolveMatch` (predicate-level); deprecated `resolveMultiView` for `.intersect` |
| 4 | Empty policy per-condition | **Correct** | — | Already per-condition with default `true` |
| 5 | Variable params truthiness | **Fixed** | SIGNIFICANT | Added `ParamValue`, `isTruthy`, `evalParamCondition` |
| 6 | Conditional shape/precedence | **Documented** | MODERATE | Channel-dependent forms; needs `List` and field/datum variants in `Condition.Defs` (integrator) |
| 7 | Wire types per channel | **Documented** | LOW | Schema-level; better in AST/JSON layer (integrator) |

### Explicitly not modeled

- DOM event propagation, capture/bubble phases
- Vega expression evaluation (returned as `none` by default; evaluable
  with a custom `PredicateEnv`)
- Field predicate evaluation against JSON scalars (returned as `none`
  by default; evaluable with a custom `PredicateEnv`)
- Scale-dependent coordinate mapping for interval selections
- Browser layout / visual nearest-datum computation
- Event stream dispatch (the connection to `Event.Stream` is intentional but
  left to a concrete dispatch layer)

### Untested paths (do not claim coverage)

- `evalPredicateCompFull` with non-opaque env on compound predicates
- `resolveIntervalViews` with interval states across >2 views
- `evalRichChannelDefWith` with custom env
- Mixed variable/selection RuntimeStore with partial unknowns in compound predicates
- Interaction of custom `PredicateEnv` with Kleene short-circuit in `evalPredicateCompFull`
- Task-namespaced open goals (step function properties, legacy specialization, resolvePointViews agreement)

### Requires integrator coordination

1. **Conditional shape and precedence** (`channeldef.ts`,
   `compile/mark/encode/conditional.ts`).
   The condition structure is channel-dependent:
   - Outer field/datum encoding → accepts array of value conditionals
   - Outer value encoding → single field/datum condition (channel-dependent) or value list
   - Evaluation: conditions in array order, invalid-value rule if applicable, then base
   `RichChannelDef.condition` is now `Option (List (ConditionalValue ...))` —
   the array form with first-match-wins semantics via `firstGuardMatch`.
   **Remaining:** distinguishing value/field/datum conditional forms.

2. **Wire types depend on channel.**
   VL v5 conditional values are typed per channel (color → string,
   opacity → number, etc.). Our `ConditionalValue.value : Json.Scalar Decimal`
   covers only constant scalars with no channel-type validation.
   Also missing: field references and datum references in conditional forms.
   **Requires** enriching `ConditionalValue` in `Condition.Defs`.

3. **Aggregate signal vs predicate.**
   `selectionResolve.js` computes per-field bounding ranges
   (`[min(lo), max(hi)]` / `[max(lo), min(hi)]`) for the aggregate *signal*
   (brush/mark rendering). This is distinct from the *predicate*, which
   should OR entries per unit then AND units (as `resolveMatch` does).
   Do not collapse disjoint per-unit ranges to their bounding box for
   data-row filtering.

## Module layout

```
Silmaril/Formats/VegaLite/
  Selection/
    Defs.lean          -- integration branch: rich AST (Parameter, SelectionConfig, ...)
    Thms.lean          -- integration branch: structural properties
    Runtime/
      Defs.lean        -- NEW: state, matching, evaluation, step, conditional, pluggable env, explicit unknowns
      Thms.lean        -- NEW: lemmas, 7 Task goals, 39 checked examples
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

8. **Pluggable evaluation.** `PredicateEnv` provides pluggable callbacks for
   expression and field predicate evaluation. `PredicateEnv.opaque = {}` is
   proved equal to the base evaluator (`evalPredicateLeafWith_opaque`).
   Custom envs can evaluate more predicates without modifying the runtime core.

9. **Explicit unknown outcomes.** `ParamLookupResult` / `lookupExplicit` /
   `evalParamConditionExplicit` distinguish "unknown param" from "empty
   selection," returning `none` instead of silently applying the empty policy.
   The original `ParamStore.lookup` and `evalParamCondition` are retained
   for backward compatibility.

10. **Unified runtime evaluation.** `RuntimeParam` / `RuntimeStore` provide
    unit-keyed stores of `RichTuple` entries with per-view resolution.
    `evalConditionTestFull` connects all existing pieces: `PredicateEnv`
    for pluggable expression/field evaluation, `resolvePointViews`/
    `resolveIntervalViews` for per-view boolean combination, `isTruthy`
    for variable params, and explicit unknown handling for missing params.
    The legacy evaluator (`evalConditionTest`) is retained; the full evaluator
    extends it. `RuntimeStore.ofSelectionStore` embeds legacy stores for
    backward compatibility testing.

11. **Earliest-success fold.** `firstGuardMatch` is a reusable generic fold
    for ordered guard evaluation with Kleene unknown semantics.  An unresolved
    earlier guard blocks all later branches (not silently skipped).  This
    models VL v5's first-match-wins conditional array evaluation.
    `evalOrderedConditions` and `evalRichChannelDef`/`evalRichChannelDefWith`
    use it.  `RichChannelDef.condition` is now `Option (List (ConditionalValue ...))`,
    so this is the standard evaluation path for all channel conditions.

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
