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
  timezoneModel : TimezoneModel       -- utcOnly | fixedOffset Int | unknownLocal | ianaZone String
  maxPrecision  : DatetimePrecision
  preEpoch      : PreEpochPolicy      -- reject | warnBoundary | allow
  d3Parse       : D3ParseSupport      -- opaque | validateOnly | execute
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

3. **Typed errors.** `TimezoneModel.ianaZone zoneName` and
   `TimezoneModel.unknownLocal` produce distinct `DatetimeError` constructors
   rather than silently treating local time as UTC.

4. **Richer pre-epoch policy.** Three levels (reject/warnBoundary/allow) vs
   the PR's boolean `strictPreEpoch`.

5. **D3 parse dimension.** Models whether the host can execute D3 time-format
   parsing (opaque/validateOnly/execute), which the PR does not capture.

6. **Future IANA zone bridging.** The `ianaZone` constructor carries
   the zone name as data, allowing callers to bridge to
   `Silmaril.Numeric.TimeZone.Named.NamedZone` when that module is wired in.
   The function-based model would need a separate out-of-band mechanism.

## Compatibility layer

To preserve the PR's simple `TemporalConfig` interface, provide:

```lean
/-- Extract the resolution function from an enumerated model. -/
def TemporalCap.toLocalToUtc (cap : TemporalCap) : Int → Except DatetimeError Int :=
  fun ticks => match cap.timezoneModel with
  | .utcOnly => .ok ticks
  | .fixedOffset m => .ok (ticks - m * 60000000000)
  | .unknownLocal => .error .unknownLocalOffset
  | .ianaZone name => .error (.insufficientFields ⟨.year⟩ s!"IANA zone {name} not instantiated")

/-- Wrap TemporalCap as a TemporalConfig for legacy callers.
Lossy: ianaZone and unknownLocal map to id (matches UTC fallback). -/
def TemporalCap.toTemporalConfig (cap : TemporalCap) : TemporalConfig :=
  { localToUtc := fun ticks =>
      match cap.timezoneModel with
      | .utcOnly => ticks
      | .fixedOffset m => ticks - m * 60000000000
      | .unknownLocal => ticks  -- fallback to UTC
      | .ianaZone _ => ticks    -- fallback to UTC
    defaultUtc := cap.timezoneModel matches .utcOnly
    maxPrecision := cap.maxPrecision
    strictPreEpoch := cap.preEpoch matches .reject }
```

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
   its `TimezoneModel`, `PreEpochPolicy`, `D3ParseSupport` types.

2. **Add the compatibility layer** (`toTemporalConfig`, `toLocalToUtc`) to
   `Temporal/Defs.lean` so the PR's `projectT`/`projectMillisT` can be
   expressed in terms of `TemporalCap`.

3. **Retire `Datetime/Events.lean`** — its types are subsumed by the PR's
   `Event/Defs.lean`, `Selection/Defs.lean`, `Condition/Defs.lean`.

4. **Update `Datetime/Boundaries.lean`** to import from the consolidated
   modules and test the enum-based `TemporalCap` through the PR's JSON
   encoder pipeline.

5. **Keep the PR's `Temporal/Thms.lean`** structure but update theorems
   to use `TemporalCap`. The existing agreement theorems transfer directly.

6. **Wire `Silmaril.Numeric.TimeZone` later.** The `ianaZone` constructor
   is an explicit future-bridging point. No imports needed now.

## What must NOT change

- The PR's `Event/`, `Selection/`, `Condition/` modules and their `Thms.lean` files
- The existing `Datetime/Defs.lean` and `Datetime/Thms.lean` (the original fixed-offset model)
- The agreement theorems between simple and rich models (`restrict_lift`, `ofFilter` round-trips)
- The worked examples' correctness (they should still produce identical JSON)
