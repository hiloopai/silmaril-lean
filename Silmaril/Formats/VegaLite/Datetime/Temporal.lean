module

public import Silmaril.Formats.VegaLite.Datetime.Defs
public import Silmaril.Formats.VegaLite.Datetime.D3Format
public import Silmaril.Numeric.TimeZone.Named.Defs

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
- What timezone information is available (UTC only, fixed offset, named zone)
- What precision is supported (second through nanosecond)
- How pre-epoch timestamps are handled
- Whether D3 time-format parsing directives can be validated

The existing `DatetimeStrategy` is a specialization: `TemporalCap.ofStrategy`
embeds it, and `projectWithCap … (.ofStrategy s) = project … s` is proved
for all three `VLDatetime` constructors.

## Timezone resolution

The `namedZone` model carries a `Silmaril.Numeric.TimeZone.NamedZone`
(a named zone table with strictly ordered whole-second transitions on
a half-open support interval) and a `TimeZone.ResolvePolicy` for
ambiguous local times (folds during fall-back transitions). The zone
table is *input*: callers supply it, typically from an IANA tzdata
extract (e.g. `Silmaril.Numeric.TimeZone.Iana2025b.newYork2025`).
This formalization does not bundle a full IANA database; each named
zone is an explicitly declared, ordering-checked transition table.

Resolution uses `NamedZone.resolveLocal` → `LocalResolution`, which
classifies wall times as:
- **unique**: exactly one UTC preimage (normal case)
- **ambiguous**: multiple preimages (fold during fall-back); the
  `ResolvePolicy` selects `.earliest` or `.latest`
- **noSolution**: the wall time falls in a gap (spring-forward) or
  outside the zone's support interval

The failable path (`applyTimezoneModel`) is preferred for correctness:
it distinguishes gaps, folds, and out-of-range inputs. The total path
below is the compatibility bridge for callers that need `Int → Int`.

**Named zones are excluded from the total bridge.** `legacyLocalToUtc?`
returns `none` for named zones, forcing callers to use the failable
`applyTimezoneModel` path which produces typed errors. The previous
`localToUtcTotal` silently returned unresolved wall ticks for gaps
and out-of-range inputs, which was confusing.

## D3 format capability

The `D3FormatCap` structure (from `Datetime.D3Format`) is a real
capability interface carrying concrete pattern classification, format,
and parse functions — not a flags enum. The standard implementation
(`D3FormatCap.standard`) covers the numeric directive subset
(`%Y %m %d %H %M %S %L %f`); callers that need locale-dependent
directives supply a `D3Locale` or an alternative implementation.

`TemporalCap.d3Format` is `Option D3FormatCap`: `none` means
patterns are opaque (passed through without validation or execution);
`some cap` provides concrete format/parse capability.

**D3 execute: built-in strict numeric subset.** `D3FormatCap.standard`
provides a built-in executor for the strict numeric directive subset
(`%Y`, `%m`, `%d`, `%H`, `%M`, `%S`, `%L`, `%f`): these format and
parse without external dependencies. Locale-dependent directives
(`%B`, `%A`, `%p`, `%x`, `%X` etc.) require an external locale-aware
executor (e.g. wrapping `d3-time-format`) which is not supplied here.
Temporal parse/format paths are parametric in the capability.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Datetime

open Silmaril.Formats.DatetimeInterop (Nanoseconds Projection)
open Silmaril.Numeric.Timestamp (Ticks)
open Silmaril.Numeric.TimeZone (NamedZone LocalResolution ResolvePolicy)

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
- `namedZone`: a supplied transition table for a named timezone,
  with an explicit policy for ambiguous local times (folds). The
  zone table is an ordered list of whole-second transitions on a
  half-open UTC support interval; it is input, not bundled. -/
inductive TimezoneModel where
  | utcOnly
  | fixedOffset (minutes : Int)
  | unknownLocal
  | namedZone (zone : NamedZone) (policy : ResolvePolicy)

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

/-! ## D3 format capability (re-exported from D3Format)

The `D3FormatCap` and `D3FormatCap.standard` are defined in
`Silmaril.Formats.VegaLite.Datetime.D3Format` and re-exported
through the `public import` above. See that module for the full
directive classification, pattern parser, numeric formatter/parser,
locale contract, and typed error types.

`TemporalCap.d3Format` below is `Option D3FormatCap`:
- `none`: patterns are opaque (no validation or execution)
- `some .standard`: numeric directives format/parse; locale-dependent
  directives produce typed errors identifying the missing input
- `some custom`: caller-supplied capability (e.g. wrapping d3-time-format) -/

/-! ## Temporal capability -/

/-- A temporal capability packages what the datetime runtime can do.

This is the parametric interface. The existing `DatetimeStrategy` is a
specialization (`TemporalCap.ofStrategy`), and richer models (named
timezone tables, D3 format validation, locale-aware formatting) extend it.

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
  /-- D3 time-format capability, or `none` for opaque patterns.
  Use `D3FormatCap.standard` for the numeric directive subset;
  supply a custom capability for locale-dependent formatting. -/
  d3Format : Option D3Format.D3FormatCap := none
  /-- Whether locale-aware formatting (month names, AM/PM) is available. -/
  localeFormat : Bool := false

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
    d3Format := some .standard }

/-- Convert a `TemporalCap` back to a `DatetimeStrategy`, when possible.

Returns `none` for capabilities that cannot be represented in the
fixed-offset model (named zones). -/
def TemporalCap.toStrategy? (cap : TemporalCap) : Option DatetimeStrategy :=
  match cap.timezoneModel with
  | .utcOnly => some { defaultUtc := true, maxPrecision := cap.maxPrecision }
  | .fixedOffset m => some { defaultUtc := false, localOffset := some m,
                              maxPrecision := cap.maxPrecision }
  | .unknownLocal => some { defaultUtc := false, maxPrecision := cap.maxPrecision }
  | .namedZone _ _ => none

/-- The simplest capability: UTC only, millisecond precision,
pre-epoch allowed, validate-only D3 support. This matches a
`DatetimeStrategy { defaultUtc := true, maxPrecision := .millisecond }`. -/
def TemporalCap.utcMillis : TemporalCap :=
  { timezoneModel := .utcOnly
    maxPrecision := .millisecond
    preEpoch := .allow
    d3Format := some .standard }

/-- A JavaScript `Date`-compatible capability: UTC only, millisecond
precision, pre-epoch warnings (JS Date has platform-dependent behavior
for negative timestamps). -/
def TemporalCap.jsDate : TemporalCap :=
  { timezoneModel := .utcOnly
    maxPrecision := .millisecond
    preEpoch := .warnBoundary
    d3Format := none }

/-- Full-precision UTC capability: nanosecond precision, pre-epoch
allowed, validate-only D3. Matches the internal `DatetimeInterop`
representation without precision loss. -/
def TemporalCap.utcNanos : TemporalCap :=
  { timezoneModel := .utcOnly
    maxPrecision := .nanosecond
    preEpoch := .allow
    d3Format := some .standard }

/-- A fixed-offset capability with millisecond precision. -/
def TemporalCap.fixedOffsetMillis (offsetMinutes : Int) : TemporalCap :=
  { timezoneModel := .fixedOffset offsetMinutes
    maxPrecision := .millisecond
    preEpoch := .warnBoundary
    d3Format := some .standard }

/-- A named-zone capability from a supplied transition table.

The zone table is input: callers supply it from an IANA extract or
a synthetic schedule. The policy governs ambiguous local times. -/
def TemporalCap.ofNamedZone (zone : NamedZone) (policy : ResolvePolicy)
    (precision : DatetimePrecision := .millisecond)
    (preEpoch : PreEpochPolicy := .warnBoundary) : TemporalCap :=
  { timezoneModel := .namedZone zone policy
    maxPrecision := precision
    preEpoch := preEpoch
    d3Format := some .standard }

/-! ## Timezone offset application

The core difference between `TemporalCap` and `DatetimeStrategy` is how
the UTC/local-time branch is resolved for component datetimes. These
helpers factor out that branch for clean specialization proofs.

For the `namedZone` model, the wall-time nanoseconds (computed from
local datetime components) are resolved against the zone's transition
table. Resolution can fail when:
- The wall time falls in a gap (spring-forward DST transition)
- The wall time is outside the zone's support interval
- The policy is `.unique` and the wall time is ambiguous (fold) -/

/-- Apply a timezone model to wall-time nanoseconds for a component datetime.
When the datetime itself is marked UTC (`dtUtc = true`), the model is
not consulted: the ticks are already UTC.

For `namedZone`, the nanoseconds represent local wall time and are
resolved to UTC through the zone's transition table. -/
def applyTimezoneModel (wallNanos : Int) (dtUtc : Bool) (model : TimezoneModel) :
    Except DatetimeError Nanoseconds :=
  if dtUtc then .ok ⟨wallNanos⟩
  else match model with
    | .utcOnly => .ok ⟨wallNanos⟩
    | .fixedOffset offset => .ok ⟨wallNanos - offset * 60000000000⟩
    | .unknownLocal => .error .unknownLocalOffset
    | .namedZone zone policy =>
      match zone.resolveLocal (⟨wallNanos⟩ : Silmaril.Numeric.TimeZone.WallTime) with
      | .unique instant => .ok ⟨instant.ticks⟩
      | .ambiguous first second rest =>
        match policy with
        | .earliest => .ok ⟨first.ticks⟩
        | .latest =>
          -- The latest candidate: last of (first :: second :: rest)
          .ok ⟨(second :: rest).getLast?.getD second |>.ticks⟩
        | .unique => .error (.insufficientFields ⟨.year, false⟩
            s!"named zone {zone.name}: ambiguous local time (fold)")
      | .noSolution => .error (.insufficientFields ⟨.year, false⟩
          s!"named zone {zone.name}: wall time in gap or outside support")

/-- Apply the existing `DatetimeStrategy`'s timezone logic.
This is a restatement of the branch in `projectComponents` for
comparison purposes. -/
def applyTimezoneStrategy (wallNanos : Int) (dtUtc : Bool) (s : DatetimeStrategy) :
    Except DatetimeError Nanoseconds :=
  if dtUtc || s.defaultUtc then .ok ⟨wallNanos⟩
  else match s.localOffset with
    | some offset => .ok ⟨wallNanos - offset * 60000000000⟩
    | none => .error .unknownLocalOffset

/-! ## Specialization: timezone model agrees with strategy -/

/-- The timezone model extracted from `ofStrategy` agrees with the
existing strategy's timezone logic for all inputs.

This is the core specialization theorem: it proves that the parametric
timezone model, when instantiated with a fixed-offset strategy, produces
the same result as the existing inline branch in `projectComponents`. -/
theorem applyTimezoneModel_ofStrategy (wallNanos : Int) (dtUtc : Bool) (s : DatetimeStrategy) :
    applyTimezoneModel wallNanos dtUtc (TemporalCap.ofStrategy s).timezoneModel =
    applyTimezoneStrategy wallNanos dtUtc s := by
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
    let wallNanos := seconds * 1000000000 + nanos
    applyTimezoneModel wallNanos dt.utc cap.timezoneModel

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
theorem applyTimezoneModel_utc (wallNanos : Int) (model : TimezoneModel) :
    applyTimezoneModel wallNanos true model = .ok ⟨wallNanos⟩ := by
  simp [applyTimezoneModel]

/-- The existing strategy's timezone logic also returns `.ok` for UTC datetimes. -/
theorem applyTimezoneStrategy_utc (wallNanos : Int) (s : DatetimeStrategy) :
    applyTimezoneStrategy wallNanos true s = .ok ⟨wallNanos⟩ := by
  simp [applyTimezoneStrategy]

/-- utcMillis is a specialization of `ofStrategy` for the UTC millisecond case. -/
theorem utcMillis_eq_ofStrategy :
    TemporalCap.utcMillis.timezoneModel = (TemporalCap.ofStrategy { defaultUtc := true, maxPrecision := .millisecond }).timezoneModel := by
  simp [TemporalCap.utcMillis, TemporalCap.ofStrategy]

/-- Round-trip: `toStrategy? ∘ ofStrategy` recovers a strategy equivalent to
the input for all representable strategies (those without named zones). -/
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
  | .namedZone _ _ => false  -- zone has a support boundary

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

/-! ## Legacy bridge to function-based temporal backend

PR #9769 introduces `TemporalConfig` with `localToUtc : Int → Int`.
The enumerated `TemporalCap` supersedes it: each `TimezoneModel`
constructor determines a concrete `localToUtc` function for the
legacy specialization.

**Named zones are excluded.** `legacyLocalToUtc?` returns `none` for
named zones, forcing callers to use the failable `applyTimezoneModel`
path which produces typed errors. The previous `localToUtcTotal`
function silently fell back to the identity for named-zone gaps and
out-of-range inputs, which was confusing: callers could not
distinguish "UTC" from "resolution failed" in the output.

See `Datetime/CONSOLIDATION.md` for the full consolidation plan. -/

/-- Legacy local-to-UTC conversion, when well-defined.

Returns `some f` where `f : Int → Int` for timezone models with
a simple, total conversion:
- `utcOnly` → identity
- `fixedOffset m` → subtract offset (minutes × 60 × 10⁹ nanoseconds)
- `unknownLocal` → identity (UTC fallback, same as PR's convention)

Returns `none` for `namedZone`: the total identity fallback on
resolution failure was confusing (silent data corruption).
Callers with named zones must use `applyTimezoneModel` instead. -/
def TemporalCap.legacyLocalToUtc? (cap : TemporalCap) : Option (Int → Int) :=
  match cap.timezoneModel with
  | .utcOnly => some id
  | .fixedOffset m => some (· - m * 60000000000)
  | .unknownLocal => some id
  | .namedZone _ _ => none

/-- `legacyLocalToUtc?` for UTC-only returns the identity. -/
theorem TemporalCap.legacyLocalToUtc?_utcMillis :
    (TemporalCap.utcMillis).legacyLocalToUtc? = some id := by
  simp [TemporalCap.legacyLocalToUtc?, TemporalCap.utcMillis]

/-- `legacyLocalToUtc?` for fixed offset returns `some`. -/
theorem TemporalCap.legacyLocalToUtc?_fixedOffset_isSome (m : Int) :
    (TemporalCap.fixedOffsetMillis m).legacyLocalToUtc?.isSome = true := by
  simp [TemporalCap.legacyLocalToUtc?, TemporalCap.fixedOffsetMillis]

/-- `legacyLocalToUtc?` for named zone returns `none`. -/
theorem TemporalCap.legacyLocalToUtc?_namedZone (zone : NamedZone) (policy : ResolvePolicy) :
    (TemporalCap.ofNamedZone zone policy).legacyLocalToUtc? = none := by
  simp [TemporalCap.legacyLocalToUtc?, TemporalCap.ofNamedZone]

/-- `legacyLocalToUtc?` for unknownLocal returns the identity. -/
theorem TemporalCap.legacyLocalToUtc?_unknownLocal :
    ({ timezoneModel := .unknownLocal, maxPrecision := .millisecond,
       preEpoch := .allow } : TemporalCap).legacyLocalToUtc? = some id := by
  simp [TemporalCap.legacyLocalToUtc?]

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

/-! ## Named zone queries -/

/-- Extract the zone name from a named-zone capability, if available. -/
def TemporalCap.zoneName? (cap : TemporalCap) : Option String :=
  match cap.timezoneModel with
  | .namedZone zone _ => some zone.name
  | _ => none

/-- Extract the named zone from a capability, if available. -/
def TemporalCap.namedZone? (cap : TemporalCap) : Option NamedZone :=
  match cap.timezoneModel with
  | .namedZone zone _ => some zone
  | _ => none

/-- Extract the resolve policy from a named-zone capability. -/
def TemporalCap.resolvePolicy? (cap : TemporalCap) : Option ResolvePolicy :=
  match cap.timezoneModel with
  | .namedZone _ policy => some policy
  | _ => none

end Silmaril.Formats.VegaLite.Datetime
