# Consolidation: Datetime/Temporal.lean vs Temporal/Defs.lean

**Branch:** `otto/vega-lite-datetime-contract` (this branch)
**PR:** #9769 at 8cf45a888434725a078bf121656ddab0b2f8356d

## Summary

PR #9769 introduces `Temporal/Defs.lean` with `TemporalConfig` (a function-based
temporal backend) and this branch introduces `Datetime/Temporal.lean` with
`TemporalCap` (an enumerated-constructor model). Both solve the same problem:
parametrize datetime resolution over the runtime timezone environment.

**Recommendation: supersede `TemporalConfig` with `TemporalCap`** and provide
a compatibility layer. The enumerated model is strictly more proof-friendly and
all of the PR's existing agreement theorems transfer.

## Type comparison

### PR's `TemporalConfig`
```lean
structure TemporalConfig where
  localToUtc   : Int → Int            -- opaque function
  defaultUtc   : Bool
  maxPrecision : DatetimePrecision
  strictPreEpoch : Bool
```

### This branch's `TemporalCap`
```lean
structure TemporalCap where
  timezoneModel : TimezoneModel       -- utcOnly | fixedOffset Int | unknownLocal | namedZone NamedZone ResolvePolicy
  maxPrecision  : DatetimePrecision
  preEpoch      : PreEpochPolicy      -- reject | warnBoundary | allow
  d3Parse       : D3ParseSupport      -- opaque | validateOnly
  localeFormat  : Bool := false
```

## Why the enum model supersedes

1. **Proof by case analysis.** `TemporalCap.ofStrategy` produces a known
   constructor (`utcOnly`, `fixedOffset`, `unknownLocal`), so
   `applyTimezoneModel_ofStrategy` is proved by cases on `dtUtc` and
   `s.defaultUtc`/`s.localOffset`. The function-based model cannot distinguish
   cases — `localToUtc` is opaque, so the PR's
   `projectComponentsT_utc_agrees` only proves the UTC path (where
   `localToUtc` is not invoked). The enum model proves agreement for
   **all** paths.

2. **Round-trip.** `TemporalCap.toStrategy?` can project back to
   `DatetimeStrategy` for the representable fragment (utcOnly, fixedOffset,
   unknownLocal). The PR's `TemporalConfig.toStrategy` is lossy: it sets
   `localOffset := none` because an arbitrary `Int → Int` function cannot
   recover the offset.

3. **Typed errors.** `TimezoneModel.namedZone zone policy` resolves
   wall times through the zone's transition table with explicit gap/overlap
   handling, producing distinct `DatetimeError` constructors for gaps,
   out-of-range, and ambiguous times with `.unique` policy.

4. **Richer pre-epoch policy.** Three levels (reject/warnBoundary/allow) vs
   the PR's boolean `strictPreEpoch`.

5. **D3 format capability.** `d3Format : Option D3FormatCap` carries a real
   capability interface (pattern classification, numeric format/parse, typed
   unsupported-directive errors, explicit locale inputs) — not a flags enum.
   `D3FormatCap.standard` covers the numeric directive subset; locale-dependent
   directives produce typed errors identifying the specific missing input.

6. **Named zone bridging.** The `namedZone` constructor carries a
   `Silmaril.Numeric.TimeZone.NamedZone` (ordered transition table) and
   a `ResolvePolicy`, resolving wall times through the zone's real
   transition table. Zone tables are input (from IANA extracts or synthetic
   schedules), not a bundled database.

## Compatibility layer

To preserve the PR's simple `TemporalConfig` interface for non-named-zone
models, provide `legacyLocalToUtc?`:

```lean
/-- Legacy local-to-UTC conversion, when well-defined.
Returns `some f` for utcOnly/fixedOffset/unknownLocal, `none` for namedZone.
The previous `localToUtcTotal` was removed: its silent identity fallback
for named-zone errors was confusing (callers could not distinguish
"UTC" from "resolution failed"). -/
def TemporalCap.legacyLocalToUtc? (cap : TemporalCap) : Option (Int → Int) :=
  match cap.timezoneModel with
  | .utcOnly => some id
  | .fixedOffset m => some (· - m * 60000000000)
  | .unknownLocal => some id
  | .namedZone _ _ => none
```

Named zones must use the failable `applyTimezoneModel` path, which
produces typed errors for gaps, folds, and out-of-range inputs.

## Agreement theorem transfer

The PR proves three agreement theorems. All transfer to the enum model:

| PR theorem | Status with `TemporalCap` |
|------------|--------------------------|
| `projectT_utcOnly_epochMillis` | Direct: same `simp` proof (epoch millis bypass timezone) |
| `projectT_epochMillis_config` | Direct: `projectWithCap` on `.epochMillis` is config-independent |
| `projectComponentsT_utc_agrees` | **Strengthened**: `applyTimezoneModel_ofStrategy` proves agreement for ALL timezone models after `ofStrategy`, not just UTC |

The PR's Thms.lean theorems (`epochMillis_configIndependent`, `zeroOffset_eq_utcOnly`, `ofStrategy_utc/precision`) all transfer via case analysis on the enum constructors.

## Event/Selection/Condition consolidation

| Concern | PR #9769 | This branch | Recommendation |
|---------|----------|-------------|----------------|
| Event grammar | `Event/Defs.lean`: 24 event types, 3-form Stream (event/derived/merge/shorthand), StreamModifiers, StreamOrDisabled, wire round-trip | `Datetime/Events.lean`: 22 event types, EventStream (event/merge/between/throttle/debounce), EventFilter, depth/query functions | **Keep PR's grammar.** It is more faithful to VL v5.21.0 schema. My `depth` and `usesPointer`/`usesKeyboard` queries can be added as optional analysis. |
| Selections | `Selection/Defs.lean`: full PointConfig/IntervalConfig, InputBinding, BrushConfig, BindingSpec, `restrict`/`lift` with `restrict_lift` | `Datetime/Events.lean`: flat SelectionDefFull, `ofSimple`/`toSimple` with `roundtrip` | **Keep PR's selection model.** It is richer (input bindings, brush config, translate/zoom). My `SelectionDefFull` is redundant. |
| Conditions | `Condition/Defs.lean`: full PredicateComp algebra with `ofFilter`/`eraseToFilter?`, `RichChannelDef` | `Datetime/Events.lean`: simpler SelectionTest/ConditionalChannelDef | **Keep PR's condition model.** It has the full predicate algebra with morphisms. |
| JSON encoding | `Json/Rich.lean`: full rich encoder | (none on this branch) | **Keep PR's encoder.** |
| Regression tests | (none in PR) | `Datetime/Boundaries.lean` | **Keep my regression tests**, updated to import from consolidated modules. |

## Concrete consolidation steps

1. **Rename and move** `Datetime/Temporal.lean` → `Temporal/Defs.lean`,
   replacing the PR's preliminary `TemporalConfig` with `TemporalCap` and
   its `TimezoneModel`, `PreEpochPolicy` types. The `D3ParseSupport` flags
   enum has been replaced by `D3FormatCap` (from `Datetime/D3Format.lean`),
   a real capability interface with pattern classification, numeric
   format/parse, typed errors, and explicit locale inputs.

2. **Add the compatibility layer** (`legacyLocalToUtc?`, `isDefaultUtc`,
   `isStrictPreEpoch`) to `Temporal/Defs.lean` so the PR's
   `projectT`/`projectMillisT` can be expressed in terms of `TemporalCap`.
   Named zones must use `applyTimezoneModel` (failable path with typed errors).

3. **Retire `Datetime/Events.lean`** — its types are subsumed by the PR's
   `Event/Defs.lean`, `Selection/Defs.lean`, `Condition/Defs.lean`.

4. **Update `Datetime/Boundaries.lean`** to import from the consolidated
   modules and test the enum-based `TemporalCap` through the PR's JSON
   encoder pipeline.

5. **Keep the PR's `Temporal/Thms.lean`** structure but update theorems
   to use `TemporalCap`. The existing agreement theorems transfer directly.

6. **`Silmaril.Numeric.TimeZone` is wired.** The `namedZone` constructor
   carries a `NamedZone` and `ResolvePolicy`, resolving through the zone's
   transition table. Zone tables are supplied as input (e.g. `Iana2025b.newYork2025`).

## What must NOT change

- The PR's `Event/`, `Selection/`, `Condition/` modules and their `Thms.lean` files
- The existing `Datetime/Defs.lean` and `Datetime/Thms.lean` (the original fixed-offset model)
- The agreement theorems between simple and rich models (`restrict_lift`, `ofFilter` round-trips)
- The worked examples' correctness (they should still produce identical JSON)
