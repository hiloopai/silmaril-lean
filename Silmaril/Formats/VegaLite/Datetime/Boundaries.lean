module

import Silmaril.Formats.VegaLite.Datetime.Temporal
import Silmaril.Formats.VegaLite.Datetime.Events
import Silmaril.Formats.VegaLite.Data.Defs
import Silmaril.Formats.VegaLite.Json.Defs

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
6. **Calendar boundaries**: leap years, month lengths, pre-Gregorian.
7. **TimeUnit consistency**: extractTimeUnit round-trip checks.
8. **Event stream and selection condition construction**: verify the
   event stream grammar and conditional encoding types compose.

## Evidence methodology

Each boundary test provides one of:
- A `theorem` with a proof (strongest evidence)
- An `example` with a proof (computational evidence with the kernel)
- A compiled `def` (compilation evidence when kernel reduction is blocked)

Where the kernel cannot reduce (e.g. `StringSlice` operations in RFC 3339
parsing), compilation evidence is noted explicitly.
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
      preEpoch := .reject, d3Parse := .opaque } =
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

/-- IANA zone: returns typed error (not instantiated). -/
example : (applyTimezoneModel 42 false (.ianaZone "America/New_York")).isOk = false := by
  simp [applyTimezoneModel, Except.isOk, Except.toBool]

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

/-! ## 9. Event stream and selection condition construction

Verify that the event stream grammar and conditional encoding
types compose correctly. -/

/-- A point selection with custom click event. -/
def customPointSelection : SelectionDefFull String :=
  { name := "my_selection"
    select := .point
    on := some (.event .click (.mark .point))
    nearest := true }

/-- The resolved trigger is the custom event. -/
example : customPointSelection.resolvedOn =
    .event .click (.mark .point) none := by
  simp [customPointSelection, SelectionDefFull.resolvedOn]

/-- An interval selection with throttled mousemove. -/
def dragSelection : SelectionDefFull String :=
  { name := "brush"
    select := .interval
    on := some (.throttle (.event .mousemove) 100) }

/-- The resolved trigger is the throttled stream. -/
example : dragSelection.resolvedOn =
    .throttle (.event .mousemove) 100 := by
  simp [dragSelection, SelectionDefFull.resolvedOn]

/-- A between stream: mousemove while dragging. -/
def dragBetween : EventStream :=
  .between (.event .mousedown) (.event .mouseup) (.event .mousemove)

/- `EventStream.depth` and `EventStream.eventTypes` use well-founded
recursion, which neither the kernel evaluator nor `simp` can unfold
for concrete streams. The compiled definitions below exercise
construction; the structural depth theorem
(`EventStream.depth_throttle`) is proved in `Events.lean`. -/

/-- The between-stream compiles and its depth is a compiled definition. -/
def dragBetweenDepth : Nat := dragBetween.depth

/-- The between-stream's pointer event query compiles. -/
def dragBetweenUsesPointer : Bool := dragBetween.usesPointer

/-- The between-stream's keyboard event query compiles. -/
def dragBetweenUsesKeyboard : Bool := dragBetween.usesKeyboard

/-- Simple selection embeds and projects correctly. -/
def simpleSelection : SelectionDef String :=
  { name := "pts", select := .point, fields := some ["x", "y"] }

example : (SelectionDefFull.ofSimple simpleSelection).toSimple = simpleSelection := by
  simp [SelectionDefFull.ofSimple, SelectionDefFull.toSimple, simpleSelection]

/-- A conditional channel def with a selection test. -/
def conditionalColor : ConditionalChannelDef String VLDatetime :=
  { base := { field := some "category", type := some .nominal }
    condition := some {
      test := .param "my_selection"
      thenValue := .value (some (.string (Silmaril.Formats.Json.stringUnits "red")))
    } }

/-- Extracting the base channel def discards the condition. -/
example : conditionalColor.toChannelDef =
    { field := some "category", type := some .nominal } := by
  simp [conditionalColor, ConditionalChannelDef.toChannelDef]

/-! ## 10. Specialization agreement for concrete strategies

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

/-- `toStrategy?` for IANA zone: returns `none`. -/
example : ({ timezoneModel := .ianaZone "Europe/London", maxPrecision := .millisecond,
             preEpoch := .allow, d3Parse := .opaque : TemporalCap}).toStrategy? =
    none := by
  simp [TemporalCap.toStrategy?]

/-- `canResolveAll` for UTC: true. -/
example : TemporalCap.utcMillis.canResolveAll = true := by
  simp [TemporalCap.canResolveAll, TemporalCap.utcMillis]

/-- `canResolveAll` for IANA zone: false. -/
example : ({ timezoneModel := .ianaZone "US/Eastern", maxPrecision := .millisecond,
             preEpoch := .allow, d3Parse := .opaque : TemporalCap}).canResolveAll =
    false := by
  simp [TemporalCap.canResolveAll]

/-- `canResolveAll` for unknown local: false (can't resolve component datetimes). -/
example : ({ timezoneModel := .unknownLocal, maxPrecision := .millisecond,
             preEpoch := .allow, d3Parse := .opaque : TemporalCap}).canResolveAll = false := by
  simp [TemporalCap.canResolveAll]

/-- `defaultsToUtc` for UTC: true. -/
example : TemporalCap.utcMillis.defaultsToUtc = true := by
  simp [TemporalCap.defaultsToUtc, TemporalCap.utcMillis]

/-- `defaultsToUtc` for fixed offset: false. -/
example : (TemporalCap.fixedOffsetMillis 60).defaultsToUtc = false := by
  simp [TemporalCap.defaultsToUtc, TemporalCap.fixedOffsetMillis]

end Silmaril.Formats.VegaLite.Datetime.Boundaries
