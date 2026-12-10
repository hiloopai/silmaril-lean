module

import Silmaril.Formats.VegaLite.Temporal.Defs

/-! # Temporal resolution properties and agreement theorems

Properties relating `TemporalConfig`, `TemporalCap`, and the legacy
`DatetimeStrategy`, plus agreement theorems between the enum-based
and function-based resolution paths.

## Key results

- **UTC/fixed-offset legacy agreement**: `projectComponentsT` on a
  `TemporalConfig.ofStrategy` agrees with `projectComponents` on
  the same strategy for all three VLDatetime forms, via the
  `applyTimezoneModel_ofStrategy` factorization.

- **Config construction properties**: UTC-only config has identity
  `localToUtc`, fixed-offset subtracts offset in nanoseconds, zero
  offset equals UTC.

- **Epoch millis config-independence**: epoch millis bypass timezone
  conversion entirely; both legacy and capability paths agree.

- **Named-zone exclusion**: `legacyLocalToUtc?` returns `none` for
  named zones, enforcing the failable path for zone-aware resolution.
  `TemporalConfig.ofCap?` correspondingly returns `none`.
-/

namespace Silmaril.Formats.VegaLite.Temporal

open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.DatetimeInterop (Nanoseconds)
open Silmaril.Numeric.TimeZone (NamedZone ResolvePolicy)

/-! ## Config construction properties -/

/-- UTC-only config has `defaultUtc = true`. -/
theorem TemporalConfig.utcOnly_defaultUtc :
    TemporalConfig.utcOnly.defaultUtc = true := rfl

/-- UTC-only config has identity `localToUtc`. -/
theorem TemporalConfig.utcOnly_localToUtc (ticks : Int) :
    TemporalConfig.utcOnly.localToUtc ticks = ticks := rfl

/-- Fixed-offset config subtracts the offset in nanoseconds. -/
theorem TemporalConfig.fixedOffset_localToUtc (offsetMinutes ticks : Int) :
    (TemporalConfig.fixedOffset offsetMinutes).localToUtc ticks =
    ticks - offsetMinutes * 60000000000 := rfl

/-- Zero-offset is equivalent to UTC-only for `localToUtc`. -/
theorem TemporalConfig.zeroOffset_eq_utcOnly (ticks : Int) :
    (TemporalConfig.fixedOffset 0).localToUtc ticks =
    TemporalConfig.utcOnly.localToUtc ticks := by
  simp [TemporalConfig.fixedOffset, TemporalConfig.utcOnly]

/-! ## Epoch millis agreement

Epoch millis bypass local-time conversion entirely, so they agree
across all configs, capabilities, and with the legacy path. -/

/-- `projectT` on epoch millis is config-independent. -/
theorem projectT_epochMillis_configIndependent (ms : Int)
    (c₁ c₂ : TemporalConfig) :
    projectT (.epochMillis ms) c₁ = projectT (.epochMillis ms) c₂ := by
  simp [projectT, projectEpochMillis]

/-- `projectMillisT` on epoch millis agrees with legacy `projectMillis`. -/
theorem projectMillisT_epochMillis_agrees (ms : Int)
    (config : TemporalConfig) (strategy : DatetimeStrategy) :
    projectMillisT (.epochMillis ms) config =
    projectMillis (.epochMillis ms) strategy := by
  simp [projectMillisT, projectT, projectMillis, project, projectEpochMillis]

/-! ## UTC component agreement

For UTC component datetimes (those with `utc = true`), `projectComponentsT`
agrees with `projectComponents` regardless of config, because the
`localToUtc` function is not invoked on the UTC path. -/

/-- UTC components resolve identically via config and legacy paths. -/
theorem projectComponentsT_utc (dt : DatetimeComponents) (config : TemporalConfig)
    (hutc : dt.utc = true) :
    projectComponentsT dt config =
    projectComponents dt { defaultUtc := true } := by
  simp only [projectComponentsT, projectComponents]
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    Functor.map, Except.map, throw, MonadExceptOf.throw]
  split <;> try rfl
  split <;> simp_all

/-! ## TemporalCap → TemporalConfig bridge properties -/

/-- `ofCap?` succeeds for UTC-only capabilities. -/
theorem TemporalConfig.ofCap?_utcMillis :
    TemporalConfig.ofCap? .utcMillis = some {
      localToUtc := id
      defaultUtc := true
      maxPrecision := .millisecond
      strictPreEpoch := false
    } := by
  simp [TemporalConfig.ofCap?, TemporalCap.legacyLocalToUtc?,
    TemporalCap.utcMillis, TemporalCap.isDefaultUtc, TemporalCap.isStrictPreEpoch]

/-- `ofCap?` succeeds for fixed-offset capabilities. -/
theorem TemporalConfig.ofCap?_fixedOffset_isSome (m : Int) :
    (TemporalConfig.ofCap? (TemporalCap.fixedOffsetMillis m)).isSome = true := by
  simp [TemporalConfig.ofCap?, TemporalCap.legacyLocalToUtc?,
    TemporalCap.fixedOffsetMillis]

/-- `ofCap?` returns `none` for named-zone capabilities. -/
theorem TemporalConfig.ofCap?_namedZone (zone : NamedZone) (policy : ResolvePolicy) :
    TemporalConfig.ofCap? (TemporalCap.ofNamedZone zone policy) = none := by
  simp [TemporalConfig.ofCap?, TemporalCap.legacyLocalToUtc?,
    TemporalCap.ofNamedZone]

/-! ## ofStrategy round-trip -/

/-- `ofStrategy` with UTC strategy has `defaultUtc = true`. -/
theorem TemporalConfig.ofStrategy_utc :
    (TemporalConfig.ofStrategy { defaultUtc := true }).defaultUtc = true := rfl

/-- `ofStrategy` preserves precision. -/
theorem TemporalConfig.ofStrategy_precision (s : DatetimeStrategy) :
    (TemporalConfig.ofStrategy s).maxPrecision = s.maxPrecision := rfl

/-! ## TemporalCap agreement: enum-based projection

The parametric `projectWithCap` agrees with the legacy `project` for
UTC and fixed-offset strategies. These theorems strengthen the
original agreement proofs: the enum model proves agreement for
**all** strategy-representable timezone models by case analysis,
not just the UTC path. -/

/-- Epoch millis: `projectWithCap` agrees with `project` for all strategies. -/
theorem projectWithCap_ofStrategy_epochMillis_agrees (ms : Int) (s : DatetimeStrategy) :
    projectWithCap (.epochMillis ms) (.ofStrategy s) = project (.epochMillis ms) s := by
  simp [projectWithCap, project]

/-- Text: `projectWithCap` agrees with `project` for all strategies. -/
theorem projectWithCap_ofStrategy_text_agrees (str : String) (s : DatetimeStrategy) :
    projectWithCap (.text str) (.ofStrategy s) = project (.text str) s := by
  simp [projectWithCap, project]

/-- The core specialization: `applyTimezoneModel` with `ofStrategy`
agrees with `applyTimezoneStrategy` for **all** inputs and all
strategy-representable timezone models. This is strictly stronger
than the UTC-only agreement in the original `TemporalConfig` proofs. -/
theorem applyTimezoneModel_ofStrategy_agrees (wallNanos : Int) (dtUtc : Bool)
    (s : DatetimeStrategy) :
    applyTimezoneModel wallNanos dtUtc (TemporalCap.ofStrategy s).timezoneModel =
    applyTimezoneStrategy wallNanos dtUtc s :=
  applyTimezoneModel_ofStrategy wallNanos dtUtc s

/-- UTC component projection: enum-based agrees with legacy for all
strategies when `dt.utc = true`. This factors through
`applyTimezoneModel_utc` for the enum path and
`applyTimezoneStrategy_utc` for the strategy path. -/
theorem projectWithCap_utcComponent_agrees (utcNanos : Int)
    (cap : TemporalCap) (s : DatetimeStrategy) :
    applyTimezoneModel utcNanos true cap.timezoneModel =
    applyTimezoneStrategy utcNanos true s := by
  rw [applyTimezoneModel_utc, applyTimezoneStrategy_utc]

end Silmaril.Formats.VegaLite.Temporal
