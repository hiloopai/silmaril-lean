module

import Silmaril.Formats.VegaLite.Datetime.Temporal
import Silmaril.Formats.VegaLite.Datetime.D3Format
import Silmaril.Formats.VegaLite.Data.Defs
import Silmaril.Formats.VegaLite.Json.Defs
import Silmaril.Numeric.TimeZone.Named.Iana2025b.Defs
meta import Silmaril.Formats.VegaLite.Datetime.Temporal
meta import Silmaril.Formats.VegaLite.Datetime.D3Format
meta import Silmaril.Numeric.TimeZone.Named.Iana2025b.Defs
meta import Silmaril.Numeric.TimeZone.Named.Defs
meta import Silmaril.Numeric.TimeZone.Defs
meta import Silmaril.Numeric.Timestamp.Defs

/-! # Datetime boundary regression tests with parametric API

This module exercises the parametric temporal capability
(`TemporalCap`) end-to-end, covering:

1. **JavaScript `Date` boundaries**: the representable range of
   `Date.getTime()` (±8.64e15 milliseconds from epoch).
2. **Pre-epoch projection**: timestamps before 1970-01-01T00:00:00Z
   with both `TemporalCap` and existing `DatetimeStrategy` paths.
3. **Precision boundaries**: millisecond truncation, sub-millisecond
   rejection, nanosecond preservation.
4. **Timezone model boundaries**: UTC-only, fixed offset, unknown local.
5. **Typed table bridge with parametric capability**: end-to-end from
   `fromScanTable` through parametric projection to JSON encoding.
6. **Calendar boundaries**: leap years, month lengths.
7. **TimeUnit consistency**: compilation evidence.
8. **Specialization agreement**: concrete strategy/capability round-trips.

## Evidence methodology

Each boundary test provides one of:
- A `theorem` with a proof (strongest evidence)
- An `example` with a proof (computational evidence with the kernel)
- A compiled `def` (compilation evidence when kernel reduction is blocked)

Where the kernel cannot reduce (e.g. `Std.Time` internals, `StringSlice`
operations in RFC 3339 parsing), compilation evidence is noted explicitly.
-/

namespace Silmaril.Formats.VegaLite.Datetime.Boundaries

open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.VegaLite.Data
open Silmaril.Formats.VegaLite.Json
open Silmaril.Formats.VegaLite
open Silmaril.Formats.DatetimeInterop (Nanoseconds)
open Silmaril.Numeric.Timestamp (Ticks)

/-! ## 1. JavaScript Date boundaries

JavaScript's `Date.getTime()` returns milliseconds since epoch.
The ECMAScript specification (ECMA-262 §21.4.1.1) defines the
time range as ±8,640,000,000,000,000 milliseconds (±100,000,000 days).

These boundaries exercise `projectEpochMillis` and `projectMillis`
at the representable limits. -/

/-- The maximum millisecond value representable by JavaScript `Date`. -/
def jsDateMaxMs : Int := 8640000000000000

/-- The minimum (most negative) millisecond value for JavaScript `Date`. -/
def jsDateMinMs : Int := -8640000000000000

/-- JS Date max: epoch millis projection preserves the value. -/
example : (projectEpochMillis jsDateMaxMs).ticks = jsDateMaxMs * 1000000 := by
  simp [projectEpochMillis, jsDateMaxMs]

/-- JS Date min: epoch millis projection preserves the value. -/
example : (projectEpochMillis jsDateMinMs).ticks = jsDateMinMs * 1000000 := by
  simp [projectEpochMillis, jsDateMinMs]

/-- JS Date max via parametric path: `projectWithCap` agrees. -/
example : projectWithCap (.epochMillis jsDateMaxMs) .utcMillis =
    .ok (projectEpochMillis jsDateMaxMs) := by
  simp [projectWithCap, jsDateMaxMs]

/-- JS Date min via parametric path: `projectWithCap` agrees. -/
example : projectWithCap (.epochMillis jsDateMinMs) .utcMillis =
    .ok (projectEpochMillis jsDateMinMs) := by
  simp [projectWithCap, jsDateMinMs]

/-- Millisecond-precision projection of JS max succeeds. -/
example : (projectMillis (.epochMillis jsDateMaxMs) {}).isOk = true := by
  simp only [projectMillis, project, projectEpochMillis, jsDateMaxMs]
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    Functor.map, Except.map, throw, MonadExceptOf.throw, Ticks.ticks]
  simp [Except.isOk, Except.toBool]

/-- Parametric millisecond projection of JS max succeeds. -/
example : (projectMillisWithCap (.epochMillis jsDateMaxMs) .utcMillis).isOk = true := by
  simp only [projectMillisWithCap, projectWithCap, projectEpochMillis, jsDateMaxMs]
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    Functor.map, Except.map, throw, MonadExceptOf.throw, Ticks.ticks]
  simp [Except.isOk, Except.toBool]

/-! ## 2. Pre-epoch projection with parametric API

Timestamps before 1970-01-01T00:00:00Z (negative ticks) are handled
according to the `PreEpochPolicy` in the capability. -/

/-- Pre-epoch epoch millis projects to negative ticks via parametric path. -/
example : projectWithCap (.epochMillis (-1000)) .utcMillis = .ok ⟨-1000000000⟩ := by
  simp [projectWithCap, projectEpochMillis]

/-- Pre-epoch with reject policy: `checkPreEpochPolicy` rejects. -/
example : checkPreEpochPolicy ⟨-1⟩
    { timezoneModel := .utcOnly, maxPrecision := .millisecond,
      preEpoch := .reject } =
    .error (.preEpochBoundary (-1)) := by
  simp [checkPreEpochPolicy]

/-- Pre-epoch with allow policy: `checkPreEpochPolicy` allows. -/
example : checkPreEpochPolicy ⟨-1⟩ .utcMillis = .ok () := by
  simp [checkPreEpochPolicy, TemporalCap.utcMillis]

/-- Pre-epoch with warnBoundary policy (from ofStrategy): allows. -/
example : checkPreEpochPolicy ⟨-1⟩
    (.ofStrategy { defaultUtc := true }) = .ok () := by
  simp [checkPreEpochPolicy, TemporalCap.ofStrategy]

/-- Zero ticks (epoch exactly) passes all policies. -/
theorem checkPreEpochPolicy_zero (cap : TemporalCap) :
    checkPreEpochPolicy ⟨0⟩ cap = .ok () := by
  simp [checkPreEpochPolicy]
  cases cap.preEpoch <;> simp

/-- Positive ticks pass all policies. -/
theorem checkPreEpochPolicy_positive (n : Nat) (cap : TemporalCap)
    (_h : 0 < n) :
    checkPreEpochPolicy ⟨(n : Int)⟩ cap = .ok () := by
  simp [checkPreEpochPolicy]
  cases cap.preEpoch <;> simp

/-! ## 3. Precision boundaries

The parametric `TemporalCap.fitsWithinPrecision` checks whether
projected ticks fit within the capability's declared precision. -/

/-- Exactly-millisecond ticks fit millisecond precision. -/
example : TemporalCap.utcMillis.fitsWithinPrecision ⟨1000000⟩ = true := by
  simp [TemporalCap.fitsWithinPrecision, TemporalCap.utcMillis]

/-- Sub-millisecond ticks do not fit millisecond precision. -/
example : TemporalCap.utcMillis.fitsWithinPrecision ⟨1000001⟩ = false := by
  simp [TemporalCap.fitsWithinPrecision, TemporalCap.utcMillis]

/-- Sub-millisecond ticks fit nanosecond precision. -/
example : TemporalCap.utcNanos.fitsWithinPrecision ⟨1000001⟩ = true := by
  simp [TemporalCap.fitsWithinPrecision, TemporalCap.utcNanos]

/-- Zero ticks fit any precision. -/
theorem fitsWithinPrecision_zero (cap : TemporalCap) :
    cap.fitsWithinPrecision ⟨0⟩ = true := by
  simp [TemporalCap.fitsWithinPrecision]
  cases cap.maxPrecision <;> simp

/-- Millisecond-aligned ticks always fit millisecond precision. -/
theorem fitsWithinPrecision_millis_aligned (n : Int) :
    TemporalCap.utcMillis.fitsWithinPrecision ⟨n * 1000000⟩ = true := by
  simp [TemporalCap.fitsWithinPrecision, TemporalCap.utcMillis, Int.mul_emod_left]

/-! ## 4. Timezone model boundaries

Exercise the timezone model for UTC-only, fixed-offset, and
unknown-local configurations. -/

/-- UTC-only: non-UTC component datetime is treated as UTC. -/
example : applyTimezoneModel 42 false .utcOnly = .ok ⟨42⟩ := by
  simp [applyTimezoneModel]

/-- Fixed offset: subtracts offset * 60 * 10^9 nanoseconds. -/
example : applyTimezoneModel 42 false (.fixedOffset 60) =
    .ok ⟨42 - 60 * 60000000000⟩ := by
  simp [applyTimezoneModel]

/-- Fixed offset +05:30 (330 minutes): offset subtraction. -/
example : applyTimezoneModel 0 false (.fixedOffset 330) =
    .ok ⟨0 - 330 * 60000000000⟩ := by
  simp [applyTimezoneModel]

/-- Fixed offset -08:00 (-480 minutes): adds time (subtracts negative). -/
example : applyTimezoneModel 0 false (.fixedOffset (-480)) =
    .ok ⟨0 - (-480) * 60000000000⟩ := by
  simp [applyTimezoneModel]

/-- Unknown local: returns typed error. -/
example : applyTimezoneModel 42 false .unknownLocal =
    .error .unknownLocalOffset := by
  simp [applyTimezoneModel]

/- Named zone: tested in section 10 below using executable assertions.
   Wall times outside the zone's support, in gaps, and in folds are exercised
   with the IANA 2025b New York fixture. -/

/-- UTC flag overrides all timezone models. -/
theorem applyTimezoneModel_utc (utcNanos : Int) (model : TimezoneModel) :
    applyTimezoneModel utcNanos true model = .ok ⟨utcNanos⟩ := by
  simp [applyTimezoneModel]

/-- `ofStrategy` with UTC produces the same result as direct UTC model. -/
example : (TemporalCap.ofStrategy { defaultUtc := true }).timezoneModel = TimezoneModel.utcOnly := by
  simp [TemporalCap.ofStrategy]

/-- `ofStrategy` with fixed offset produces fixedOffset model. -/
example : (TemporalCap.ofStrategy { defaultUtc := false, localOffset := some 60 }).timezoneModel =
    TimezoneModel.fixedOffset 60 := by
  simp [TemporalCap.ofStrategy]

/-! ## 5. Component datetime projection with parametric API

Exercise `projectComponentsWithCap` for specific calendar dates. -/

/-- UTC component datetime: 2024-01-15T00:00:00Z (epoch day 19737).
Year 2024, month index 0 (January), date 15. -/
def jan2024_15_utc : DatetimeComponents :=
  { year := 2024, month := ⟨0, by omega⟩, date := some 15, utc := true }

/-- Epoch millis boundary check: 2024-01-15 epoch millis is 1705276800000. -/
example : projectWithCap (.epochMillis 1705276800000) .utcMillis =
    .ok ⟨1705276800000 * 1000000⟩ := by
  simp [projectWithCap, projectEpochMillis]

/-- Component datetime via parametric path projects same as via strategy for UTC.

When `dt.utc = true`, both `projectComponentsWithCap` and `projectComponents`
compute the same UTC nanoseconds, because the timezone model / strategy is
not consulted — the UTC flag short-circuits to `.ok ⟨utcNanos⟩`. The proof
delegates to `applyTimezoneModel_utc` for the parametric path and
`applyTimezoneStrategy_utc` for the strategy path. -/
theorem component_utc_parametric_agreement (utcNanos : Int)
    (cap : TemporalCap) (s : DatetimeStrategy) :
    applyTimezoneModel utcNanos true cap.timezoneModel =
    applyTimezoneStrategy utcNanos true s := by
  rw [applyTimezoneModel_utc, applyTimezoneStrategy_utc]

/-! ## 6. Calendar boundaries

Leap years, month boundaries, and extreme years. -/

/-- February 29 in a leap year: 2024 is a leap year. -/
def feb29_2024 : DatetimeComponents :=
  { year := 2024, month := ⟨1, by omega⟩, date := some 29, utc := true }

/-- February 29 of a non-leap year (2023). -/
def feb29_2023 : DatetimeComponents :=
  { year := 2023, month := ⟨1, by omega⟩, date := some 29, utc := true }

/- Calendar validity checks are compiled but not kernel-reduced:
`Std.Time.Year.Offset.isLeap` is opaque to the kernel evaluator,
so `decide` / `native_decide` cannot reduce `CivilDate.Valid` or
`isLeapYear` for concrete years. The compiled definitions above
exercise the calendar construction path; a full calendar regression
would require `native_decide` (policy-excluded) or an alternative
leap-year implementation that the kernel can evaluate.

Calendar correctness is separately established in
`Silmaril.Numeric.Gregorian.Thms`. -/

/-- The civil date structure for Feb 29, 2024 is well-formed as a type. -/
example : feb29_2024.toCivilDate = { year := 2024, month := 2, day := 29 } := by rfl

/-- The civil date structure for Feb 29, 2023. -/
example : feb29_2023.toCivilDate = { year := 2023, month := 2, day := 29 } := by rfl

/-! ## 7. TimeUnit consistency

`ticksToComponents` and `extractTimeUnit` delegate to
`CivilDate.ofEpochDay`, which uses `Std.Time` internals that are
opaque to the kernel evaluator. The compiled definitions below
exercise the pipeline path; concrete value tests would require
`native_decide` (policy-excluded) or an independent epoch-day
implementation that the kernel can evaluate.

The epoch-day round-trip is separately proved in
`Silmaril.Numeric.Gregorian.Thms`. -/

/-- `ticksToComponents` compiles for epoch-zero input. -/
def epochZeroComponents : DatetimeComponents := ticksToComponents ⟨0⟩

/-- `extractTimeUnit` compiles for epoch-zero input. -/
def epochZeroYearUnit : TimeUnitComponents := extractTimeUnit ⟨0⟩ .year

/-! ## 8. Typed table bridge with parametric capability

Exercise the full pipeline: construct a typed table, project temporal
values using the parametric capability, encode to JSON. -/

/-- A minimal typed table schema for temporal boundary testing. -/
abbrev boundarySchema : Silmaril.Formats.Csv.Typed.Schema Unit :=
  { width := 2
    kind := fun _ => ([], ()) }

/-- A single-row table with an epoch-millis temporal value.
This exercises the typed table → VL inline data → JSON pipeline. -/
def boundaryTable : Silmaril.Formats.Csv.Typed.Table boundarySchema (fun () => String) :=
  [ fun | ⟨0, _⟩ => some "1705276800000" | ⟨1, _⟩ => some "42" ]

def boundaryNames : Fin 2 → String := fun
  | ⟨0, _⟩ => "timestamp"
  | ⟨1, _⟩ => "value"

/-- Cell encoder using parametric capability path.
Column 0: epoch millis as number, projected through `projectMillisWithCap`.
Column 1: quantitative numeric value. -/
def boundaryEncode (cap : TemporalCap) : (i : Fin boundarySchema.width) →
    Option String → CellValue VLDatetime := fun
  | ⟨0, _⟩ => fun
    | some s => match s.toInt? with
      | some ms =>
        match projectMillisWithCap (.epochMillis ms) cap with
        | .ok v => .number ⟨v < 0, v.natAbs, 0⟩
        | .error _ => .null
      | none => .null
    | none => .null
  | ⟨1, _⟩ => fun
    | some s => match s.toNat? with
      | some n => .number ⟨false, n, 0⟩
      | none => .string s
    | none => .null

/-- Bridge the boundary table to VL inline data with UTC millis capability. -/
def boundaryData : InlineData VLDatetime :=
  fromScanTable boundaryNames (boundaryEncode .utcMillis) boundaryTable

/-- Row count preserved through the parametric bridge. -/
example : boundaryData.rowCount = 1 := by rfl

/-- A chart using the parametric-bridge data. -/
def boundarySpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.inline boundaryData))
    (mark := { mark := .bar })
    (encoding := some {
      x := some { field := some "timestamp", type := some .temporal }
      y := some { field := some "value", type := some .quantitative }
    })

/-- JSON encoding of the boundary spec. -/
def boundaryJson : Silmaril.Formats.Json.Ast :=
  encodeConcreteSpec boundarySpec
    (description := "Boundary test: typed table with parametric temporal capability")

/-- The boundary JSON is a compiled definition exercising the full
parametric pipeline end-to-end. -/
example : (boundaryJson : Silmaril.Formats.Json.Ast) = boundaryJson := rfl

/-! ## 9. Specialization agreement for concrete strategies

Exercise the specialization theorem for specific strategies to provide
concrete computational evidence alongside the general proofs. -/

/-- UTC strategy specialization: `ofStrategy` produces `.utcOnly`. -/
example : (TemporalCap.ofStrategy { defaultUtc := true }).timezoneModel = .utcOnly := by
  simp [TemporalCap.ofStrategy]

/-- Fixed +05:30 specialization: `ofStrategy` produces `.fixedOffset 330`. -/
example : (TemporalCap.ofStrategy { defaultUtc := false, localOffset := some 330 }).timezoneModel =
    .fixedOffset 330 := by
  simp [TemporalCap.ofStrategy]

/-- Unknown local specialization: `ofStrategy` produces `.unknownLocal`. -/
example : (TemporalCap.ofStrategy { defaultUtc := false }).timezoneModel =
    .unknownLocal := by
  simp [TemporalCap.ofStrategy]

/-- `toStrategy?` round-trip for UTC: recovers a UTC strategy. -/
example : (TemporalCap.ofStrategy { defaultUtc := true }).toStrategy? =
    some { defaultUtc := true, maxPrecision := .millisecond } := by
  simp [TemporalCap.ofStrategy, TemporalCap.toStrategy?]

/-- `toStrategy?` for named zone: returns `none`. -/
example : (TemporalCap.ofNamedZone Silmaril.Numeric.TimeZone.Iana2025b.newYork2025 .earliest).toStrategy? =
    none := by
  simp [TemporalCap.ofNamedZone, TemporalCap.toStrategy?]

/-- `canResolveAll` for UTC: true. -/
example : TemporalCap.utcMillis.canResolveAll = true := by
  simp [TemporalCap.canResolveAll, TemporalCap.utcMillis]

/-- `canResolveAll` for named zone: false (zone has support boundary). -/
example : (TemporalCap.ofNamedZone Silmaril.Numeric.TimeZone.Iana2025b.newYork2025 .earliest).canResolveAll =
    false := by
  simp [TemporalCap.ofNamedZone, TemporalCap.canResolveAll]

/-- `canResolveAll` for unknown local: false (can't resolve component datetimes). -/
example : ({ timezoneModel := .unknownLocal, maxPrecision := .millisecond,
             preEpoch := .allow : TemporalCap}).canResolveAll = false := by
  simp [TemporalCap.canResolveAll]

/-- `defaultsToUtc` for UTC: true. -/
example : TemporalCap.utcMillis.defaultsToUtc = true := by
  simp [TemporalCap.defaultsToUtc, TemporalCap.utcMillis]

/-- `defaultsToUtc` for fixed offset: false. -/
example : (TemporalCap.fixedOffsetMillis 60).defaultsToUtc = false := by
  simp [TemporalCap.defaultsToUtc, TemporalCap.fixedOffsetMillis]

end Silmaril.Formats.VegaLite.Datetime.Boundaries

/-! ## 10. Named-zone temporal resolution (executable assertions)

Exercise the parametric temporal capability with the IANA 2025b
`America/New_York` fixture. The named-zone model resolves wall times
through the zone's real transition table with an explicit gap/overlap
policy. These are executable assertions (`#guard`): the Lean compiler
evaluates the expression at elaboration time and checks the result.

The zone table is *input* (not a bundled database): callers supply it
from an IANA extract such as `Silmaril.Numeric.TimeZone.Iana2025b`.
This section demonstrates the distinction. -/

open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Numeric.TimeZone
open Silmaril.Numeric.TimeZone.Iana2025b

/- Helper: construct a named-zone capability for New York 2025. -/
private def nyEarliest : TemporalCap :=
  TemporalCap.ofNamedZone newYork2025 .earliest

private def nyLatest : TemporalCap :=
  TemporalCap.ofNamedZone newYork2025 .latest

/- Helper: wall-time nanoseconds from seconds since epoch. -/
private def wallNs (seconds : Int) : Int := seconds * 1000000000

/- ## 10a. Outside zone support: resolution fails

The zone covers `[2025-01-01, 2026-01-01)` UTC. Wall times outside
this range have no preimage in the zone's transition table. -/

-- Wall time at epoch (1970-01-01): outside zone support
#guard (applyTimezoneModel (wallNs 0) false
    (.namedZone newYork2025 .earliest)).isOk = false

-- Wall time far in the future: outside zone support
#guard (applyTimezoneModel (wallNs 2000000000) false
    (.namedZone newYork2025 .earliest)).isOk = false

/- ## 10b. Normal resolution: unique preimage

Mid-January 2025: EST (UTC-5), no ambiguity. The wall time
2025-01-15 12:00:00 EST = 2025-01-15 17:00:00 UTC.
UTC seconds for 2025-01-15 17:00:00: 1736960400
Wall seconds for 2025-01-15 12:00:00 EST: 1736960400 - 18000 = 1736942400
Wait — the wall nanoseconds are the local reading, not UTC.
Actually for this test: wall 12:00 EST → resolve → UTC 17:00.
Wall ns = (epochDay * 86400 + 12*3600) * 1e9 for local 2025-01-15.
But it's simpler to work in terms of seconds since epoch on the local clock.

EST offset: -18000s. So wall = utc + offset_ns.
For utc=1736960400 (2025-01-15 17:00:00 UTC):
  wall = 1736960400 * 1e9 + (-18000 * 1e9) = (1736960400 - 18000) * 1e9
  wall = 1736942400 * 1e9

The zone resolves this wall time to utc=1736960400. -/
#guard (applyTimezoneModel (wallNs 1736942400) false
    (.namedZone newYork2025 .earliest)) =
  .ok ⟨wallNs 1736960400⟩

/- ## 10c. Spring-forward gap: resolution fails (noSolution)

March 9, 2025, 02:00-03:00 local: the gap from EST→EDT.
Transition at UTC 1741503600 (2025-03-09 07:00:00 UTC).
EST offset: -18000, EDT offset: -14400.
Wall 02:30 EST = UTC 1741503600 + 1800 - 18000 ... actually this is complex.

The wall clock skips from 02:00 to 03:00 local.
Wall 02:00 EST = 1741503600 * 1e9 + (-18000 * 1e9) = (1741503600 - 18000) * 1e9
  = 1741485600 * 1e9
Wall 03:00 EDT = 1741503600 * 1e9 + (-14400 * 1e9) = (1741503600 - 14400) * 1e9
  = 1741489200 * 1e9

A wall time in the gap, e.g. 02:30 local = 1741485600 + 1800 = 1741487400:
This wall time has no preimage. -/
#guard (applyTimezoneModel (wallNs 1741487400) false
    (.namedZone newYork2025 .earliest)).isOk = false

/- ## 10d. Fall-back fold: ambiguous resolution with policy

November 2, 2025, 01:00-02:00 local: the fold from EDT→EST.
Transition at UTC 1762063200 (2025-11-02 06:00:00 UTC).
EDT offset: -14400, EST offset: -18000.

Wall 01:00 EDT = 1762063200 - 14400 = 1762048800 (but as local seconds this is
1762063200 * 1e9 + (-14400 * 1e9) → actually the wall reading is on the local
axis, so wall = utc + offset.

Let me compute properly.
Before transition (EDT, offset -14400):
  segment covers [1741503600, 1762063200) UTC
  wall range: [1741503600 - 14400, 1762063200 - 14400) = [1741489200, 1762048800)

After transition (EST, offset -18000):
  segment covers [1762063200, 1767225600) UTC
  wall range: [1762063200 - 18000, 1767225600 - 18000) = [1762045200, 1767207600)

The fold is wall [1762045200, 1762048800) — these wall seconds have two preimages.
Wall 1762045200 (= 2025-11-02 01:00:00 local):
  EDT preimage: 1762045200 + 14400 = 1762059600 UTC
  EST preimage: 1762045200 + 18000 = 1762063200 UTC

Earliest picks 1762059600, latest picks 1762063200. -/
#guard (applyTimezoneModel (wallNs 1762045200) false
    (.namedZone newYork2025 .earliest)) =
  .ok ⟨wallNs 1762059600⟩

#guard (applyTimezoneModel (wallNs 1762045200) false
    (.namedZone newYork2025 .latest)) =
  .ok ⟨wallNs 1762063200⟩

/- ## 10e. Legacy bridge: legacyLocalToUtc?

The legacy bridge returns `Option (Int → Int)`: `some` for simple
timezone models, `none` for named zones (which require the failable
`applyTimezoneModel` path). This replaces `localToUtcTotal`, which
silently fell back to the identity for named-zone errors. -/

-- Named zone: legacy bridge returns none (no silent identity fallback)
#guard nyEarliest.legacyLocalToUtc?.isNone = true
#guard nyLatest.legacyLocalToUtc?.isNone = true

-- UTC: legacy bridge returns some (identity)
#guard TemporalCap.utcMillis.legacyLocalToUtc?.isSome = true

-- Fixed offset: legacy bridge returns some
#guard (TemporalCap.fixedOffsetMillis 330).legacyLocalToUtc?.isSome = true

/- ## 10f. UTC flag overrides named zone

Component datetimes with `utc = true` bypass the zone entirely. -/
#guard (applyTimezoneModel (wallNs 42) true (.namedZone newYork2025 .earliest)) =
  .ok ⟨wallNs 42⟩

/- ## 10g. Zone queries -/
#guard nyEarliest.zoneName? = some "America/New_York"
#guard nyEarliest.namedZone?.isSome = true
#guard nyEarliest.resolvePolicy?.isSome = true
#guard nyLatest.resolvePolicy?.isSome = true
#guard TemporalCap.utcMillis.zoneName? = none
#guard TemporalCap.utcMillis.namedZone? = none

/- ## 10h. Public API gap/fold assertions via projectComponentsWithCap

These exercise the **public** projection API (not the lower-level
`applyTimezoneModel`) to verify that component-based datetime inputs
correctly propagate DST gap errors and fold disambiguation. -/

/- Spring-forward gap through public API: March 9, 2025 02:30 AM local
in America/New_York.  The gap (02:00–03:00 local) means this wall time
has no preimage. `projectComponentsWithCap` returns an error. -/
#guard (projectComponentsWithCap
    { year := 2025, month := ⟨2, by omega⟩, date := some 9,
      hours := ⟨2, by omega⟩, minutes := ⟨30, by omega⟩ }
    nyEarliest).isOk = false

/- Fall-back fold through public API: November 2, 2025 01:00 AM local
in America/New_York.  This wall time is ambiguous (EDT and EST both
cover it).  With `.earliest` policy, resolution picks the EDT preimage
(earlier UTC instant). -/
#guard (projectComponentsWithCap
    { year := 2025, month := ⟨10, by omega⟩, date := some 2,
      hours := ⟨1, by omega⟩ }
    nyEarliest).isOk = true

/- Same fold with `.latest` policy picks the EST preimage
(later UTC instant).  Both succeed but produce different ticks. -/
#guard (projectComponentsWithCap
    { year := 2025, month := ⟨10, by omega⟩, date := some 2,
      hours := ⟨1, by omega⟩ }
    nyLatest).isOk = true

/- The two fold resolutions are distinct: `.earliest` ≠ `.latest`. -/
#guard (projectComponentsWithCap
    { year := 2025, month := ⟨10, by omega⟩, date := some 2,
      hours := ⟨1, by omega⟩ }
    nyEarliest) ≠
  (projectComponentsWithCap
    { year := 2025, month := ⟨10, by omega⟩, date := some 2,
      hours := ⟨1, by omega⟩ }
    nyLatest)

/- ## 11. D3 format capability

The D3 format capability is `Option D3FormatCap` on `TemporalCap`.
Standard capabilities provide a built-in strict numeric directive
subset (`%Y`, `%m`, `%d`, `%H`, `%M`, `%S`, `%L`, `%f`);
locale-dependent D3 executor is not supplied (requires external binding).
Temporal parse/format paths are parametric in the capability. -/

/- 11a. Capability presence on caps -/

-- Standard capabilities carry D3 format
#guard TemporalCap.utcMillis.d3Format.isSome = true
#guard (TemporalCap.ofStrategy { defaultUtc := true }).d3Format.isSome = true

-- Named zone cap has standard D3 format
#guard (TemporalCap.ofNamedZone newYork2025 .earliest).d3Format.isSome = true

-- jsDate has no D3 format (opaque patterns)
#guard TemporalCap.jsDate.d3Format.isNone = true

/- 11b. D3 pattern classification through capability -/

-- Classify via the standard capability
#guard (D3Format.D3FormatCap.standard.classifyPattern "%Y-%m-%d").isNumericOnly = true
#guard (D3Format.D3FormatCap.standard.classifyPattern "%B %d, %Y").isNumericOnly = false
#guard (D3Format.D3FormatCap.standard.classifyPattern "%H:%M:%S.%f").isNumericOnly = true

/- 11c. D3 format/parse through capability -/

-- Format through standard capability
#guard D3Format.D3FormatCap.standard.format
    (D3Format.D3FormatCap.standard.classifyPattern "%Y-%m-%d")
    { year := 2025, month := 3, day := 9 } none none =
  .ok "2025-03-09"

-- Parse through standard capability
#guard D3Format.D3FormatCap.standard.parse
    (D3Format.D3FormatCap.standard.classifyPattern "%Y-%m-%d")
    "2025-03-09" =
  .ok { year := 2025, month := 3, day := 9 }

/- 11d. Locale-dependent directives produce typed errors -/

-- %B without locale → localeRequired error with specific requirement
#guard (D3Format.D3FormatCap.standard.format
    (D3Format.D3FormatCap.standard.classifyPattern "%B %d, %Y")
    { year := 2025, month := 3, day := 9 } none none).isOk = false

-- %Z without offset string → localeRequired error
#guard (D3Format.D3FormatCap.standard.format
    (D3Format.D3FormatCap.standard.classifyPattern "%Z")
    {} none none).isOk = false

-- Unsupported directives are enumerable
#guard (D3Format.D3FormatCap.standard.classifyPattern "%B %p %Z").unsupportedDirectives.length = 3
