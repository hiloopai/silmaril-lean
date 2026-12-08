module

public import Silmaril.Formats.VegaLite.Datetime.Defs

/-! # Parametric temporal backend for Vega-Lite

This module introduces `TemporalConfig`, a structure that abstracts
the datetime resolution strategy.  The existing `DatetimeStrategy`
(fixed UTC offset) is one instance; callers can supply richer backends
(e.g. IANA-zone-aware resolution via `Silmaril.Numeric.TimeZone`).

## Design

The VL core AST is already parametric in `Temporal : Type`.  The
datetime layer concretizes this via `VLDatetime` and `DatetimeStrategy`.
`TemporalConfig` captures the *resolution contract* — the interface
that the datetime bridge requires — so that the JSON encoder, examples,
and tests can be written once and instantiated with different backends.

**Why a structure, not a typeclass.** The VL AST explicitly threads
`Temporal` as a type parameter, and callers may construct specs with
different zones in the same program.  A structure parameter is
consistent with this design; a typeclass would create ambiguity.

## Legacy compatibility

`TemporalConfig.ofStrategy` wraps the existing `DatetimeStrategy` as a
`TemporalConfig`, preserving the fixed-offset behavior exactly.
`TemporalConfig.utcOnly` provides a minimal zero-offset backend.

## Relationship to rich model

The `TemporalConfig` controls *resolution* (how VLDatetime values map to
nanosecond ticks).  The rich event/selection model in
`VegaLite.Selection.Defs` is orthogonal: it controls *interaction*.
Both can be composed independently on the same spec.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Temporal

open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.DatetimeInterop (Nanoseconds)

/-- A temporal backend configuration for Vega-Lite datetime resolution.

The backend provides:
1. `localToUtc` — convert local nanosecond ticks to UTC nanosecond ticks
   (subtracting the UTC offset for the given instant)
2. `maxPrecision` — the maximum fractional-second precision this backend retains
3. `preEpochPolicy` — whether to reject or accept pre-1970 timestamps

The resolution pipeline is:
  VLDatetime → (component projection) → local ticks → localToUtc → UTC Nanoseconds

For UTC-only backends, `localToUtc` is the identity. -/
structure TemporalConfig where
  /-- Convert local nanosecond ticks to UTC nanosecond ticks.
  For UTC-only backends, this is `id`. For fixed-offset backends,
  this subtracts `offset * 60 * 10^9`. For zone-aware backends,
  this performs the zone lookup. -/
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
      | none => ticks  -- if no offset, treat as UTC (matches legacy behavior on the UTC path)
    defaultUtc := strategy.defaultUtc
    maxPrecision := strategy.maxPrecision }

/-- Fixed-offset backend from an explicit offset in minutes. -/
def TemporalConfig.fixedOffset (offsetMinutes : Int)
    (precision : DatetimePrecision := .millisecond) : TemporalConfig :=
  { localToUtc := fun ticks => ticks - offsetMinutes * 60000000000
    defaultUtc := false
    maxPrecision := precision }

/-- Convert a `TemporalConfig` back to a `DatetimeStrategy` for legacy
callers. This is lossy: zone-aware backends collapse to their `defaultUtc`
flag without preserving the zone. -/
def TemporalConfig.toStrategy (config : TemporalConfig) : DatetimeStrategy :=
  { defaultUtc := config.defaultUtc
    maxPrecision := config.maxPrecision
    -- The local offset cannot be recovered from an arbitrary localToUtc function.
    -- Legacy callers who need a specific offset should use ofStrategy/fixedOffset.
    localOffset := none }

/-! ## Resolution via TemporalConfig -/

/-- Project component-form datetime to nanosecond ticks using a `TemporalConfig`.
Mirrors `Datetime.projectComponents` but uses the config's `localToUtc` instead
of the fixed offset subtraction. -/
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
      return ⟨localNanos⟩  -- already UTC
    else
      return ⟨config.localToUtc localNanos⟩

/-- Project any VLDatetime to nanosecond ticks using a `TemporalConfig`. -/
def projectT (dt : VLDatetime) (config : TemporalConfig) :
    Except DatetimeError Nanoseconds :=
  match dt with
  | .text s => (projectText s).map (·.ticks)
  | .components c => projectComponentsT c config
  | .epochMillis ms => .ok (projectEpochMillis ms)

/-- Project to millisecond precision using a `TemporalConfig`. -/
def projectMillisT (dt : VLDatetime) (config : TemporalConfig) :
    Except DatetimeError Int := do
  let ticks ← projectT dt config
  let millis := ticks.ticks / 1000000
  if ticks.ticks % 1000000 ≠ 0 then
    throw DatetimeError.subPrecision
  return millis

/-! ## Agreement between legacy and config paths -/

/-- For UTC-only resolution, `projectT` agrees with `project` using
a UTC strategy. -/
theorem projectT_utcOnly_epochMillis (ms : Int) :
    projectT (.epochMillis ms) TemporalConfig.utcOnly =
    project (.epochMillis ms) { defaultUtc := true } := by
  simp [projectT, project, projectEpochMillis]

/-- For epoch millis inputs, `projectT` agrees with `project`
regardless of config (epoch millis bypass local-time conversion). -/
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
    Functor.map, Except.map, throw, MonadExceptOf.throw, throwThe, Throw.throw]
  simp only [hutc, Bool.true_or, ↓reduceIte]
  -- Both sides now have identical match structures; split to close each branch
  cases dt.validateDateDay with
  | error _ => rfl
  | ok _ =>
    cases dt.toCivilDate.toEpochDay? with
    | none => rfl
    | some _ => rfl

end Silmaril.Formats.VegaLite.Temporal
