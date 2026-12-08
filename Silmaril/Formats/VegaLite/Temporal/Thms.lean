module

import Silmaril.Formats.VegaLite.Temporal.Defs

/-! # Temporal config structural properties

Properties relating `TemporalConfig` to the legacy `DatetimeStrategy`,
and agreement theorems between the two paths.
-/

namespace Silmaril.Formats.VegaLite.Temporal

open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.DatetimeInterop (Nanoseconds)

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
across all configs and with the legacy path. -/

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
    Functor.map, Except.map, throw, MonadExceptOf.throw, throwThe, Throw.throw]
  simp only [hutc, Bool.true_or, ↓reduceIte]
  cases dt.validateDateDay with
  | error _ => rfl
  | ok _ =>
    cases dt.toCivilDate.toEpochDay? with
    | none => rfl
    | some _ => rfl

/-! ## ofStrategy round-trip

`ofStrategy` wraps a `DatetimeStrategy` as a `TemporalConfig`.  For
UTC datetimes, this produces identical results.  For local datetimes
with `localOffset = some n`, the config's `localToUtc` matches the
legacy subtraction. -/

/-- `ofStrategy` with UTC strategy has `defaultUtc = true`. -/
theorem TemporalConfig.ofStrategy_utc :
    (TemporalConfig.ofStrategy { defaultUtc := true }).defaultUtc = true := rfl

/-- `ofStrategy` preserves precision. -/
theorem TemporalConfig.ofStrategy_precision (s : DatetimeStrategy) :
    (TemporalConfig.ofStrategy s).maxPrecision = s.maxPrecision := rfl

end Silmaril.Formats.VegaLite.Temporal
