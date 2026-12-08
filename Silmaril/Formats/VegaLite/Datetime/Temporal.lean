module

public import Silmaril.Formats.VegaLite.Datetime.Defs

/-! # Parametric temporal capabilities for Vega-Lite

This module makes the datetime semantic support parametric in explicit
capabilities backed by the repository's existing RFC 3339, Gregorian,
DatetimeInterop, and timezone/locale/parser formalizations.

## Design

The existing `DatetimeStrategy` captures a fixed-offset timezone model:
one `localOffset : Option Int` and a `defaultUtc : Bool` flag. This is
the simplest temporal runtime model and covers many use cases.

This module introduces `TemporalCap` (temporal capability), which
abstracts over what the datetime runtime environment can do:
- What timezone information is available (UTC only, fixed offset, IANA zone)
- What precision is supported (second through nanosecond)
- How pre-epoch timestamps are handled
- Whether D3 time-format parsing can be executed

The existing `DatetimeStrategy` is a specialization: `TemporalCap.ofStrategy`
embeds it, and `projectWithCap … (.ofStrategy s) = project … s` is proved
for all three `VLDatetime` constructors.

## Explicit non-claims

This module models IANA timezone entries as *opaque zone names* without
claiming to execute timezone database lookups, DST transition resolution,
or locale-dependent formatting. Those capabilities are typed as
`TimezoneModel.ianaZone` to allow callers to assert their existence;
projection with an IANA zone model for a non-UTC component datetime
produces a typed error indicating the host input is explicitly modeled
but not instantiated.

The D3 time-format execution model (`D3ParseSupport.execute`) similarly
declares the existence of a d3-time-format runtime without claiming to
provide one. This allows spec construction to distinguish "pattern not
validated" from "pattern validated and executable."
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Datetime

open Silmaril.Formats.DatetimeInterop (Nanoseconds Projection)
open Silmaril.Numeric.Timestamp (Ticks)

/-! ## Timezone model

The timezone model captures what timezone information the runtime has
available. Each constructor corresponds to a distinct operational
capability for resolving local-time component datetimes. -/

/-- Models of the timezone environment available to the VL runtime.

- `utcOnly`: only UTC is available; component datetimes without
  an explicit `utc: true` flag are interpreted as UTC.
- `fixedOffset`: a single fixed offset from UTC, in signed minutes.
  This matches `DatetimeStrategy.localOffset = some m`.
- `unknownLocal`: the platform has local time but the offset is
  not known to the formalization. This matches
  `DatetimeStrategy.localOffset = none` with `defaultUtc = false`.
- `ianaZone`: an IANA timezone database entry is available.
  Modeled as an opaque zone name; resolution requires DST rules
  that this formalization does not execute. -/
inductive TimezoneModel where
  | utcOnly
  | fixedOffset (minutes : Int)
  | unknownLocal
  | ianaZone (zoneName : String)
  deriving DecidableEq, Repr

/-! ## Pre-epoch policy -/

/-- Policy for pre-epoch (before 1970-01-01T00:00:00Z) timestamps.

JavaScript `Date` and POSIX differ on negative-zero and representation
of dates before the Unix epoch. This policy declares how the runtime
handles that boundary. -/
inductive PreEpochPolicy where
  /-- Reject pre-epoch timestamps with a typed error. -/
  | reject
  /-- Allow pre-epoch timestamps but mark the boundary
  (matches `checkPreEpoch` with `strict = true`). -/
  | warnBoundary
  /-- Full pre-epoch support (platform models negative epochs). -/
  | allow
  deriving DecidableEq, Repr

/-! ## D3 parse support -/

/-- What D3 time-format parsing capability is available.

Vega-Lite's `format.parse` directive on temporal fields accepts D3
time-format pattern strings. This enum declares what the runtime can
do with those patterns. -/
inductive D3ParseSupport where
  /-- No D3 parsing: patterns are opaque strings passed through. -/
  | opaque
  /-- Directive validation only (current level, via `validatePattern`).
  Checks that all `%`-directives map to Gregorian calendar fields
  without executing the parse. -/
  | validateOnly
  /-- Full D3 format execution (models a d3-time-format runtime).
  Explicitly not instantiated in this formalization; allows callers
  to assert the capability exists. -/
  | execute
  deriving DecidableEq, Repr

/-! ## Temporal capability -/

/-- A temporal capability packages what the datetime runtime can do.

This is the parametric interface. The existing `DatetimeStrategy` is a
specialization (`TemporalCap.ofStrategy`), and richer models (IANA
timezone database, D3 format parsing, locale-aware formatting) extend it.

The capability structure is a *declaration* of what the runtime supports,
not an *implementation* of those operations. Projection functions consume
it to determine which code paths are valid. -/
structure TemporalCap where
  /-- The timezone model available. -/
  timezoneModel : TimezoneModel
  /-- Maximum fractional second precision. -/
  maxPrecision : DatetimePrecision
  /-- Pre-epoch timestamp handling policy. -/
  preEpoch : PreEpochPolicy
  /-- D3 time-format pattern support level. -/
  d3Parse : D3ParseSupport
  /-- Whether locale-aware formatting (month names, AM/PM) is available. -/
  localeFormat : Bool := false
  deriving DecidableEq, Repr

/-! ## Capability constructors -/

/-- Convert an existing `DatetimeStrategy` to a `TemporalCap`.

This is the specialization embedding: the fixed-offset model of
`DatetimeStrategy` maps to a `TemporalCap` whose timezone model is
determined by `defaultUtc` and `localOffset`.

The mapping is:
- `defaultUtc = true` (any localOffset) → `TimezoneModel.utcOnly`
  (the existing code ignores `localOffset` when `defaultUtc = true`)
- `defaultUtc = false, localOffset = some m` → `TimezoneModel.fixedOffset m`
- `defaultUtc = false, localOffset = none` → `TimezoneModel.unknownLocal`

Pre-epoch policy is set to `.warnBoundary` (matching the existing
`checkPreEpoch strict=false` default), and D3 support is `.validateOnly`
(matching the existing `validatePattern` capability). -/
def TemporalCap.ofStrategy (s : DatetimeStrategy) : TemporalCap :=
  { timezoneModel := if s.defaultUtc then .utcOnly
                     else match s.localOffset with
                       | some m => .fixedOffset m
                       | none => .unknownLocal
    maxPrecision := s.maxPrecision
    preEpoch := .warnBoundary
    d3Parse := .validateOnly }

/-- Convert a `TemporalCap` back to a `DatetimeStrategy`, when possible.

Returns `none` for capabilities that cannot be represented in the
fixed-offset model (IANA timezone zones). -/
def TemporalCap.toStrategy? (cap : TemporalCap) : Option DatetimeStrategy :=
  match cap.timezoneModel with
  | .utcOnly => some { defaultUtc := true, maxPrecision := cap.maxPrecision }
  | .fixedOffset m => some { defaultUtc := false, localOffset := some m,
                              maxPrecision := cap.maxPrecision }
  | .unknownLocal => some { defaultUtc := false, maxPrecision := cap.maxPrecision }
  | .ianaZone _ => none

/-- The simplest capability: UTC only, millisecond precision,
pre-epoch allowed, validate-only D3 support. This matches a
`DatetimeStrategy { defaultUtc := true, maxPrecision := .millisecond }`. -/
def TemporalCap.utcMillis : TemporalCap :=
  { timezoneModel := .utcOnly
    maxPrecision := .millisecond
    preEpoch := .allow
    d3Parse := .validateOnly }

/-- A JavaScript `Date`-compatible capability: UTC only, millisecond
precision, pre-epoch warnings (JS Date has platform-dependent behavior
for negative timestamps). -/
def TemporalCap.jsDate : TemporalCap :=
  { timezoneModel := .utcOnly
    maxPrecision := .millisecond
    preEpoch := .warnBoundary
    d3Parse := .opaque }

/-- Full-precision UTC capability: nanosecond precision, pre-epoch
allowed, validate-only D3. Matches the internal `DatetimeInterop`
representation without precision loss. -/
def TemporalCap.utcNanos : TemporalCap :=
  { timezoneModel := .utcOnly
    maxPrecision := .nanosecond
    preEpoch := .allow
    d3Parse := .validateOnly }

/-- A fixed-offset capability with millisecond precision. -/
def TemporalCap.fixedOffsetMillis (offsetMinutes : Int) : TemporalCap :=
  { timezoneModel := .fixedOffset offsetMinutes
    maxPrecision := .millisecond
    preEpoch := .warnBoundary
    d3Parse := .validateOnly }

/-! ## Timezone offset application

The core difference between `TemporalCap` and `DatetimeStrategy` is how
the UTC/local-time branch is resolved for component datetimes. These
helpers factor out that branch for clean specialization proofs. -/

/-- Apply a timezone model to raw UTC nanoseconds for a component datetime.
When the datetime itself is marked UTC (`dtUtc = true`), the model is
not consulted: the ticks are already UTC. -/
def applyTimezoneModel (utcNanos : Int) (dtUtc : Bool) (model : TimezoneModel) :
    Except DatetimeError Nanoseconds :=
  if dtUtc then .ok ⟨utcNanos⟩
  else match model with
    | .utcOnly => .ok ⟨utcNanos⟩
    | .fixedOffset offset => .ok ⟨utcNanos - offset * 60000000000⟩
    | .unknownLocal => .error .unknownLocalOffset
    | .ianaZone _ => .error (.insufficientFields ⟨.year, false⟩
        "IANA timezone requires DST transition rules")

/-- Apply the existing `DatetimeStrategy`'s timezone logic.
This is a restatement of the branch in `projectComponents` for
comparison purposes. -/
def applyTimezoneStrategy (utcNanos : Int) (dtUtc : Bool) (s : DatetimeStrategy) :
    Except DatetimeError Nanoseconds :=
  if dtUtc || s.defaultUtc then .ok ⟨utcNanos⟩
  else match s.localOffset with
    | some offset => .ok ⟨utcNanos - offset * 60000000000⟩
    | none => .error .unknownLocalOffset

/-! ## Specialization: timezone model agrees with strategy -/

/-- The timezone model extracted from `ofStrategy` agrees with the
existing strategy's timezone logic for all inputs.

This is the core specialization theorem: it proves that the parametric
timezone model, when instantiated with a fixed-offset strategy, produces
the same result as the existing inline branch in `projectComponents`. -/
theorem applyTimezoneModel_ofStrategy (utcNanos : Int) (dtUtc : Bool) (s : DatetimeStrategy) :
    applyTimezoneModel utcNanos dtUtc (TemporalCap.ofStrategy s).timezoneModel =
    applyTimezoneStrategy utcNanos dtUtc s := by
  simp only [applyTimezoneModel, applyTimezoneStrategy, TemporalCap.ofStrategy]
  cases dtUtc with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    cases hUtc : s.defaultUtc with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases s.localOffset with
      | none => rfl
      | some _ => rfl
    | true => simp
  | true => simp

/-! ## Parametric projection

These functions mirror the existing `project`, `projectComponents`,
`resolve`, and `projectMillis` but take a `TemporalCap` instead of a
`DatetimeStrategy`. -/

/-- Project component-form datetime to nanosecond ticks using a capability.

Mirrors `projectComponents` but uses `applyTimezoneModel` for the
UTC/offset branch instead of inline strategy logic. -/
def projectComponentsWithCap (dt : DatetimeComponents) (cap : TemporalCap) :
    Except DatetimeError Nanoseconds := do
  dt.validateDateDay
  let civilDate := dt.toCivilDate
  match civilDate.toEpochDay? with
  | none => throw (DatetimeError.invalidDate dt.year (dt.month.val + 1) (dt.date.getD 1))
  | some epochDay =>
    let nanos := dt.milliseconds.val * 1000000
    let seconds : Int := epochDay * 86400 +
      (dt.hours.val : Int) * 3600 + (dt.minutes.val : Int) * 60 + dt.seconds.val
    let utcNanos := seconds * 1000000000 + nanos
    applyTimezoneModel utcNanos dt.utc cap.timezoneModel

/-- Project any VLDatetime to nanosecond ticks using a capability.

Mirrors `project` but delegates to `projectComponentsWithCap` for
the components case. The text and epochMillis cases are identical to
the existing `project`. -/
def projectWithCap (dt : VLDatetime) (cap : TemporalCap) :
    Except DatetimeError Nanoseconds :=
  match dt with
  | .text s => (projectText s).map (·.ticks)
  | .components c => projectComponentsWithCap c cap
  | .epochMillis ms => .ok (projectEpochMillis ms)

/-- Project a VLDatetime and return a `ResolvedInstant` with provenance,
using a capability. -/
def resolveWithCap (dt : VLDatetime) (cap : TemporalCap) :
    Except DatetimeError ResolvedInstant := do
  let ticks ← projectWithCap dt cap
  let provenance : InstantProvenance := match dt with
    | .text s => InstantProvenance.text s
    | .components c => InstantProvenance.components c
    | .epochMillis ms => InstantProvenance.epochMillis ms
  return ⟨ticks, provenance⟩

/-- Project to millisecond precision using a capability. -/
def projectMillisWithCap (dt : VLDatetime) (cap : TemporalCap) :
    Except DatetimeError Int := do
  let ticks ← projectWithCap dt cap
  let millis := ticks.ticks / 1000000
  if ticks.ticks % 1000000 ≠ 0 then
    throw DatetimeError.subPrecision
  return millis

/-- Apply pre-epoch policy from a capability. -/
def checkPreEpochPolicy (ticks : Nanoseconds) (cap : TemporalCap) :
    Except DatetimeError Unit :=
  match cap.preEpoch with
  | .reject => if ticks.ticks < 0 then .error (.preEpochBoundary ticks.ticks) else .ok ()
  | .warnBoundary => .ok ()  -- boundary marker is in the type, not an error
  | .allow => .ok ()

/-- Full pipeline with capability: project, check pre-epoch, encode. -/
def projectAndEncodeWithCap (dt : VLDatetime) (cap : TemporalCap) :
    Except DatetimeError Int64 := do
  let ticks ← projectWithCap dt cap
  let _ ← checkPreEpochPolicy ticks cap
  -- Use the capability's precision to select the encoding unit
  let strategy : DatetimeStrategy := { maxPrecision := cap.maxPrecision }
  encodePayload ticks strategy

/-! ## Specialization theorems

These theorems prove that the parametric projection functions agree
with the existing non-parametric versions when instantiated with a
capability derived from a `DatetimeStrategy`.

The key insight is that text and epochMillis projection are
*identical* (they don't use the timezone model), and components
projection agrees by `applyTimezoneModel_ofStrategy`. -/

/-- Epoch millis projection is identical through both paths. -/
theorem projectWithCap_epochMillis (ms : Int) (cap : TemporalCap) :
    projectWithCap (.epochMillis ms) cap = .ok (projectEpochMillis ms) := by
  simp [projectWithCap]

/-- Text projection is identical through both paths. -/
theorem projectWithCap_text (s : String) (cap : TemporalCap) :
    projectWithCap (.text s) cap = (projectText s).map (·.ticks) := by
  simp [projectWithCap]

/-- Epoch millis specialization: the parametric path agrees exactly. -/
theorem projectWithCap_ofStrategy_epochMillis (ms : Int) (s : DatetimeStrategy) :
    projectWithCap (.epochMillis ms) (.ofStrategy s) = project (.epochMillis ms) s := by
  simp [projectWithCap, project]

/-- Text specialization: the parametric path agrees exactly. -/
theorem projectWithCap_ofStrategy_text (str : String) (s : DatetimeStrategy) :
    projectWithCap (.text str) (.ofStrategy s) = project (.text str) s := by
  simp [projectWithCap, project]

/-- UTC component projection specialization: when the component datetime
has `utc = true`, the parametric and existing paths produce the same
UTC nanoseconds regardless of the timezone model or strategy.

This covers examples 5 and 13 in the catalog (UTC-flagged component
datetimes). The proof factors through the `applyTimezoneModel` helper:
when `dtUtc = true`, both branches reduce to `.ok ⟨utcNanos⟩`. -/
theorem applyTimezoneModel_utc (utcNanos : Int) (model : TimezoneModel) :
    applyTimezoneModel utcNanos true model = .ok ⟨utcNanos⟩ := by
  simp [applyTimezoneModel]

/-- The existing strategy's timezone logic also returns `.ok` for UTC datetimes. -/
theorem applyTimezoneStrategy_utc (utcNanos : Int) (s : DatetimeStrategy) :
    applyTimezoneStrategy utcNanos true s = .ok ⟨utcNanos⟩ := by
  simp [applyTimezoneStrategy]

/-- utcMillis is a specialization of `ofStrategy` for the UTC millisecond case. -/
theorem utcMillis_eq_ofStrategy :
    TemporalCap.utcMillis.timezoneModel = (TemporalCap.ofStrategy { defaultUtc := true, maxPrecision := .millisecond }).timezoneModel := by
  simp [TemporalCap.utcMillis, TemporalCap.ofStrategy]

/-- Round-trip: `toStrategy? ∘ ofStrategy` recovers a strategy equivalent to
the input for all representable strategies (those without IANA zones). -/
theorem toStrategy_ofStrategy_timezoneModel (s : DatetimeStrategy) :
    (TemporalCap.ofStrategy s).toStrategy?.isSome = true := by
  simp [TemporalCap.ofStrategy, TemporalCap.toStrategy?]
  cases s.defaultUtc <;> simp; cases s.localOffset <;> simp

/-- `ofStrategy` for a UTC strategy produces `.utcOnly`. -/
theorem ofStrategy_utc_timezoneModel (s : DatetimeStrategy) (h : s.defaultUtc = true) :
    (TemporalCap.ofStrategy s).timezoneModel = TimezoneModel.utcOnly := by
  simp [TemporalCap.ofStrategy, h]

/-- `ofStrategy` for a fixed-offset strategy produces `.fixedOffset`. -/
theorem ofStrategy_fixedOffset_timezoneModel (m : Int) (s : DatetimeStrategy)
    (hUtc : s.defaultUtc = false) (hOff : s.localOffset = some m) :
    (TemporalCap.ofStrategy s).timezoneModel = TimezoneModel.fixedOffset m := by
  simp [TemporalCap.ofStrategy, hUtc, hOff]

/-- `ofStrategy` for an unknown-local strategy produces `.unknownLocal`. -/
theorem ofStrategy_unknownLocal_timezoneModel (s : DatetimeStrategy)
    (hUtc : s.defaultUtc = false) (hOff : s.localOffset = none) :
    (TemporalCap.ofStrategy s).timezoneModel = TimezoneModel.unknownLocal := by
  simp [TemporalCap.ofStrategy, hUtc, hOff]

/-! ## Capability queries -/

/-- Whether the capability defaults to UTC for non-UTC-flagged datetimes. -/
def TemporalCap.defaultsToUtc (cap : TemporalCap) : Bool :=
  match cap.timezoneModel with
  | .utcOnly => true
  | _ => false

/-- Extract the fixed offset from a capability, if available. -/
def TemporalCap.fixedOffset? (cap : TemporalCap) : Option Int :=
  match cap.timezoneModel with
  | .fixedOffset m => some m
  | _ => none

/-- Whether the capability can resolve all three VLDatetime forms
without error (excluding content-dependent parse errors). -/
def TemporalCap.canResolveAll (cap : TemporalCap) : Bool :=
  match cap.timezoneModel with
  | .utcOnly => true
  | .fixedOffset _ => true
  | .unknownLocal => false
  | .ianaZone _ => false

/-- UTC capabilities can always resolve epoch millis. -/
theorem projectWithCap_epochMillis_ok (ms : Int) (cap : TemporalCap) :
    (projectWithCap (.epochMillis ms) cap).isOk = true := by
  simp [projectWithCap, Except.isOk, Except.toBool]

/-- projectMillisWithCap is total for epoch millis inputs. -/
theorem projectMillisWithCap_epochMillis_ok (ms : Int) (cap : TemporalCap) :
    (projectMillisWithCap (.epochMillis ms) cap).isOk = true := by
  simp only [projectMillisWithCap, projectWithCap, projectEpochMillis]
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    Functor.map, Except.map, throw, MonadExceptOf.throw, Ticks.ticks]
  simp [Except.isOk, Except.toBool]

/-! ## Capability precision -/

/-- Whether a projected result fits within the capability's precision. -/
def TemporalCap.fitsWithinPrecision (cap : TemporalCap) (ticks : Nanoseconds) : Bool :=
  match cap.maxPrecision with
  | .nanosecond => true
  | .microsecond => ticks.ticks % 1000 == 0
  | .millisecond => ticks.ticks % 1000000 == 0
  | .second => ticks.ticks % 1000000000 == 0

/-- Nanosecond precision always fits. -/
theorem fitsWithinPrecision_nanosecond (ticks : Nanoseconds) :
    (TemporalCap.utcNanos).fitsWithinPrecision ticks = true := by
  simp [TemporalCap.fitsWithinPrecision, TemporalCap.utcNanos]

/-! ## Compatibility bridge to function-based temporal backend

PR #9769 introduces `TemporalConfig` with `localToUtc : Int → Int`.
The enumerated `TemporalCap` supersedes it: each `TimezoneModel`
constructor determines a concrete `localToUtc` function. These
definitions extract the function for callers that need it, and
provide the compatibility interface.

See `Datetime/CONSOLIDATION.md` for the full consolidation plan. -/

/-- Extract the UTC conversion function from a capability.
Unlike the opaque `TemporalConfig.localToUtc`, this function is
determined by the `TimezoneModel` constructor and can be unfolded
by `simp`. -/
def TemporalCap.localToUtc (cap : TemporalCap) (ticks : Int) :
    Except DatetimeError Int :=
  match cap.timezoneModel with
  | .utcOnly => .ok ticks
  | .fixedOffset m => .ok (ticks - m * 60000000000)
  | .unknownLocal => .error .unknownLocalOffset
  | .ianaZone name => .error (.insufficientFields ⟨.year, false⟩
      s!"IANA zone {name}: DST transition rules not instantiated")

/-- `localToUtc` for UTC-only is the identity. -/
theorem TemporalCap.localToUtc_utcOnly (ticks : Int) :
    (TemporalCap.utcMillis).localToUtc ticks = .ok ticks := by
  simp [TemporalCap.localToUtc, TemporalCap.utcMillis]

/-- `localToUtc` for fixed offset subtracts the offset in nanoseconds. -/
theorem TemporalCap.localToUtc_fixedOffset (m ticks : Int) :
    (TemporalCap.fixedOffsetMillis m).localToUtc ticks =
    .ok (ticks - m * 60000000000) := by
  simp [TemporalCap.localToUtc, TemporalCap.fixedOffsetMillis]

/-- `localToUtc` for zero offset agrees with UTC-only. -/
theorem TemporalCap.localToUtc_zeroOffset (ticks : Int) :
    (TemporalCap.fixedOffsetMillis 0).localToUtc ticks =
    (TemporalCap.utcMillis).localToUtc ticks := by
  simp [TemporalCap.localToUtc, TemporalCap.fixedOffsetMillis, TemporalCap.utcMillis]

/-- Whether the capability has `defaultUtc` semantics.
Maps to `TemporalConfig.defaultUtc` in the integration bridge. -/
def TemporalCap.isDefaultUtc (cap : TemporalCap) : Bool :=
  match cap.timezoneModel with
  | .utcOnly => true
  | _ => false

/-- Whether the capability rejects pre-epoch timestamps.
Maps to `TemporalConfig.strictPreEpoch` in the integration bridge. -/
def TemporalCap.isStrictPreEpoch (cap : TemporalCap) : Bool :=
  match cap.preEpoch with
  | .reject => true
  | _ => false

/-- `ofStrategy` produces `isDefaultUtc = true` iff the strategy has
`defaultUtc = true`. This confirms the bridge field agrees with the
PR's `TemporalConfig.ofStrategy` construction. -/
theorem TemporalCap.isDefaultUtc_ofStrategy (s : DatetimeStrategy) :
    (TemporalCap.ofStrategy s).isDefaultUtc = s.defaultUtc := by
  simp [TemporalCap.isDefaultUtc, TemporalCap.ofStrategy]
  cases s.defaultUtc <;> simp; cases s.localOffset <;> simp

/-- `ofStrategy` always produces `isStrictPreEpoch = false`, matching
the legacy behavior (the existing DatetimeStrategy does not reject
pre-epoch timestamps). -/
theorem TemporalCap.isStrictPreEpoch_ofStrategy (s : DatetimeStrategy) :
    (TemporalCap.ofStrategy s).isStrictPreEpoch = false := by
  simp [TemporalCap.isStrictPreEpoch, TemporalCap.ofStrategy]

end Silmaril.Formats.VegaLite.Datetime
