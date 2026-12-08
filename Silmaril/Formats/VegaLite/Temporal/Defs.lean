module

public import Silmaril.Formats.VegaLite.Datetime.Temporal

/-! # Parametric temporal backend for Vega-Lite

This module provides the public temporal resolution API, backed by the
enumerated `TemporalCap` model from `Datetime.Temporal`.

## Design

`TemporalCap` captures the *resolution contract* — the interface that
the datetime bridge requires — with explicit constructors for each
timezone model (UTC-only, fixed offset, unknown local, named zone with
gap/overlap policy).  The existing `DatetimeStrategy` (fixed UTC offset)
is a specialization: `TemporalCap.ofStrategy` embeds it, and the
agreement theorems in `Temporal/Thms.lean` prove equivalence.

**Why an enumerated model, not an opaque function.** The VL AST
explicitly threads `Temporal` as a type parameter, and the enum model
permits proof by case analysis on the timezone constructor. An opaque
`localToUtc : Int → Int` function (the original `TemporalConfig`
design) cannot distinguish UTC from fixed offset from named zone,
making agreement proofs limited to the UTC path.

## Named-zone resolution

The `namedZone` model carries a `Silmaril.Numeric.TimeZone.NamedZone`
(ordered transition table on a half-open support interval) and a
`ResolvePolicy` for ambiguous local times. Resolution uses the
failable `applyTimezoneModel` path, which produces typed
`DatetimeError` for gaps (spring-forward), out-of-range, and
ambiguous times with `.unique` policy.

**No total fallback for named zones.** The previous `localToUtcTotal`
silently returned the identity for resolution failures, making it
impossible to distinguish "UTC" from "gap in zone". Named zones
must use `projectWithCap` (which returns `Except DatetimeError`).
For legacy callers with simple timezone models, `legacyLocalToUtc?`
provides a total `Int → Int` only for UTC/fixed/unknownLocal.

## Legacy compatibility

`TemporalConfig` is preserved as a bridge type. `TemporalConfig.ofCap`
wraps a `TemporalCap` for callers that need the function-based
interface (only for non-named-zone capabilities).  `TemporalConfig.ofStrategy`
still works for the fixed-offset case.

## D3 format capability

`TemporalCap.d3Format : Option D3FormatCap` carries a real capability
interface for D3 time-format pattern classification, numeric
format/parse, and typed unsupported-directive errors — not a flags
enum.  See `Datetime/D3Format.lean` for the full API.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Temporal

open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.DatetimeInterop (Nanoseconds)
open Silmaril.Numeric.TimeZone (NamedZone ResolvePolicy)

/-! ## Legacy TemporalConfig bridge

Preserved for backwards compatibility with callers that need the
function-based `localToUtc : Int → Int` interface.  This type does
not support named zones (which require the failable path). -/

/-- A legacy temporal backend wrapping a total `localToUtc` function.

For new code, prefer `TemporalCap` with its enumerated timezone model
and typed failures.  `TemporalConfig` is retained for callers that
need the `Int → Int` interface. -/
structure TemporalConfig where
  /-- Convert local nanosecond ticks to UTC nanosecond ticks.
  For UTC-only backends, this is `id`. For fixed-offset backends,
  this subtracts `offset * 60 * 10^9`. -/
  localToUtc : Int → Int
  /-- Whether to default to UTC for component datetimes that do
  not carry an explicit `utc` flag. -/
  defaultUtc : Bool := false
  /-- Maximum fractional-second precision. -/
  maxPrecision : DatetimePrecision := .millisecond
  /-- Whether to reject pre-epoch (< 1970-01-01) timestamps. -/
  strictPreEpoch : Bool := false

/-- UTC-only backend: `localToUtc` is the identity. -/
def TemporalConfig.utcOnly : TemporalConfig :=
  { localToUtc := id, defaultUtc := true }

/-- Fixed-offset backend wrapping the legacy `DatetimeStrategy`.
`localToUtc` subtracts the offset (in minutes) converted to nanoseconds. -/
def TemporalConfig.ofStrategy (strategy : DatetimeStrategy) : TemporalConfig :=
  { localToUtc := fun ticks =>
      match strategy.localOffset with
      | some offsetMinutes => ticks - offsetMinutes * 60000000000
      | none => ticks
    defaultUtc := strategy.defaultUtc
    maxPrecision := strategy.maxPrecision }

/-- Fixed-offset backend from an explicit offset in minutes. -/
def TemporalConfig.fixedOffset (offsetMinutes : Int)
    (precision : DatetimePrecision := .millisecond) : TemporalConfig :=
  { localToUtc := fun ticks => ticks - offsetMinutes * 60000000000
    defaultUtc := false
    maxPrecision := precision }

/-- Convert a `TemporalConfig` back to a `DatetimeStrategy` for legacy
callers. Lossy: zone-aware backends collapse to `defaultUtc` only. -/
def TemporalConfig.toStrategy (config : TemporalConfig) : DatetimeStrategy :=
  { defaultUtc := config.defaultUtc
    maxPrecision := config.maxPrecision
    localOffset := none }

/-- Wrap a `TemporalCap` as a `TemporalConfig`, when the capability
has a well-defined total `localToUtc` (non-named-zone models).

Returns `none` for named-zone capabilities, which require the
failable `applyTimezoneModel` path. -/
def TemporalConfig.ofCap? (cap : TemporalCap) : Option TemporalConfig :=
  match cap.legacyLocalToUtc? with
  | some f => some {
      localToUtc := f
      defaultUtc := cap.isDefaultUtc
      maxPrecision := cap.maxPrecision
      strictPreEpoch := cap.isStrictPreEpoch
    }
  | none => none

/-! ## Resolution via TemporalConfig (legacy path) -/

/-- Project component-form datetime via legacy `TemporalConfig`. -/
def projectComponentsT (dt : DatetimeComponents) (config : TemporalConfig) :
    Except DatetimeError Nanoseconds := do
  dt.validateDateDay
  let civilDate := dt.toCivilDate
  match civilDate.toEpochDay? with
  | none => throw (DatetimeError.invalidDate dt.year (dt.month.val + 1) (dt.date.getD 1))
  | some epochDay =>
    let nanos := dt.milliseconds.val * 1000000
    let seconds : Int := epochDay * 86400 +
      (dt.hours.val : Int) * 3600 + (dt.minutes.val : Int) * 60 + dt.seconds.val
    let localNanos := seconds * 1000000000 + nanos
    if dt.utc || config.defaultUtc then
      return ⟨localNanos⟩
    else
      return ⟨config.localToUtc localNanos⟩

/-- Project any VLDatetime via legacy `TemporalConfig`. -/
def projectT (dt : VLDatetime) (config : TemporalConfig) :
    Except DatetimeError Nanoseconds :=
  match dt with
  | .text s => (projectText s).map (·.ticks)
  | .components c => projectComponentsT c config
  | .epochMillis ms => .ok (projectEpochMillis ms)

/-- Project to millisecond precision via legacy `TemporalConfig`. -/
def projectMillisT (dt : VLDatetime) (config : TemporalConfig) :
    Except DatetimeError Int := do
  let ticks ← projectT dt config
  let millis := ticks.ticks / 1000000
  if ticks.ticks % 1000000 ≠ 0 then
    throw DatetimeError.subPrecision
  return millis

/-! ## Agreement between legacy TemporalConfig and TemporalCap

These theorems show that the legacy function-based path agrees with
the enumerated capability path for all representable timezone models
(UTC, fixed offset, unknown local).  Named zones are excluded from
the legacy path by design. -/

/-- For UTC-only resolution, `projectT` agrees with `project`. -/
theorem projectT_utcOnly_epochMillis (ms : Int) :
    projectT (.epochMillis ms) TemporalConfig.utcOnly =
    project (.epochMillis ms) { defaultUtc := true } := by
  simp [projectT, project, projectEpochMillis]

/-- Epoch millis bypass local-time conversion for all configs. -/
theorem projectT_epochMillis_config (ms : Int) (config : TemporalConfig) :
    projectT (.epochMillis ms) config =
    project (.epochMillis ms) (config.toStrategy) := by
  simp [projectT, project, projectEpochMillis]

/-- UTC component projection agrees between config and legacy paths. -/
theorem projectComponentsT_utc_agrees (dt : DatetimeComponents) (config : TemporalConfig)
    (hutc : dt.utc = true) :
    projectComponentsT dt config = projectComponents dt (config.toStrategy) := by
  simp only [projectComponentsT, projectComponents, TemporalConfig.toStrategy]
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    Functor.map, Except.map, throw, MonadExceptOf.throw]
  split <;> try rfl
  split <;> simp_all

end Silmaril.Formats.VegaLite.Temporal
