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
| Interval selection state (bounds) | `Runtime/Defs` | `IntervalBound`, `CellValueOrd` |
| Point matching (subset, toggle) | `Runtime/Defs` | `tupleMatches`, `hasTuple`, `removeTuple` |
| Interval matching (bound checking) | `Runtime/Defs` | `inBound`, `inAllBounds` |
| Parameter predicate evaluation | `Runtime/Defs` | `evalParameterPredicate` with empty policy |
| Compound predicates (and/or/not) | `Runtime/Defs` | `evalPredicateComp` with Kleene three-valued logic |
| `ConditionTest` evaluation | `Runtime/Defs` | `.test` and `.param` variants |
| Small-step transitions | `Runtime/Defs` | `step`: indicate, toggle, brush, clear |
| Trace execution | `Runtime/Defs` | `runTrace`, `runTraceEmpty` |
| Multi-view resolution | `Runtime/Defs` | `resolveMultiView`: global/union/intersect |
| Conditional encoding evaluation | `Runtime/Defs` | `evalRichChannelDef`, `evalConditionalValue` |
| Store/state lemmas | `Runtime/Thms` | emptiness, lookup, update |
| Evaluation determinacy | `Runtime/Thms` | `.param` and `.selection` always return `some` |
| Empty-policy interaction | `Runtime/Thms` | `empty=true` passes, `empty=false` fails on empty store |
| Double negation | `Runtime/Thms` | `not (not sel)` = `sel` for selection predicates |
| 8 checked example transitions | `Runtime/Thms` | indicate/clear, toggle, brush, predicate match/no-match, compound AND, empty policy AND, conditional value/fallback, multi-view union/global |

### Explicitly not modeled

- DOM event propagation, capture/bubble phases
- Vega expression evaluation (predicates with `.expr` return `none`)
- Field predicate evaluation against JSON scalars (returned as `none`)
- Scale-dependent coordinate mapping for interval selections
- Browser layout / visual nearest-datum computation
- Event stream dispatch (the connection to `Event.Stream` is intentional but
  left to a concrete dispatch layer)

## Module layout

```
Silmaril/Formats/VegaLite/
  Selection/
    Defs.lean          -- integration branch: rich AST (Parameter, SelectionConfig, ...)
    Thms.lean          -- integration branch: structural properties
    Runtime/
      Defs.lean        -- NEW: state, matching, evaluation, step, conditional
      Runtime/Thms.lean -- NEW: lemmas, Task goals, 8 checked examples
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
   value comparison for interval bound checking. The `Unit` instance suffices
   for structural semantics checks; a real `Temporal` instance plugs in
   datetime comparison.

4. **Kleene three-valued logic.** Predicate evaluation returns `Option Bool`
   to handle opaque Vega expressions and field predicates gracefully. Boolean
   connectives short-circuit correctly under three-valued semantics.

5. **Task-namespaced open goals.** Four step-function properties
   (`step_clear_idempotent`, `step_clear_isEmpty`, `step_indicate_singleton`,
   `step_brush_replaces`) are stated as `Task` propositions with conditional
   theorems, per branch policy.

## Commits

| SHA | Description |
|---|---|
| `73c369c3e8` | Fix nested-inductive default parameter bug in Event/Defs.lean; fix `autoImplicit = false` in Selection/Defs.lean |
| `4301c4c2c8` | Add Selection/Runtime/Defs.lean (475 lines) and Selection/Runtime/Thms.lean (391 lines) |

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
- Vega selection store model: <https://vega.github.io/vega/docs/selections/#stores>
- Integration draft PR: #9769 on `feat/vega-lite-rich-events`
