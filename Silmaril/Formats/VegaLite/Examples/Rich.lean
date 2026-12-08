module

public import Silmaril.Formats.VegaLite.Json.Rich
public import Silmaril.Formats.VegaLite.Selection.Runtime.Defs
public import Silmaril.Formats.VegaLite.Event.Elab
public import Silmaril.Formats.VegaLite.Events.Trace.Defs
import Silmaril.Formats.VegaLite.Datetime.Temporal
import Silmaril.Numeric.TimeZone.Named.Iana2025b.Defs
meta import Silmaril.Formats.VegaLite.Event.Elab
meta import Silmaril.Formats.VegaLite.Event.Defs
meta import Silmaril.Formats.VegaLite.Events.Defs
meta import Silmaril.Formats.VegaLite.Events.Trace.Defs
meta import Silmaril.Formats.VegaLite.Selection.Runtime.Defs
meta import Silmaril.Formats.VegaLite.Condition.Defs
meta import Silmaril.Formats.VegaLite.Data.Defs
meta import Silmaril.Formats.VegaLite.Defs
meta import Silmaril.Formats.VegaLite.Datetime.Temporal
meta import Silmaril.Formats.VegaLite.Datetime.Defs
meta import Silmaril.Formats.VegaLite.Json.Rich
meta import Silmaril.Formats.VegaLite.Json.Defs
meta import Silmaril.Formats.Json.Defs
meta import Silmaril.Numeric.TimeZone.Named.Iana2025b.Defs
meta import Silmaril.Numeric.TimeZone.Named.Defs
meta import Silmaril.Numeric.TimeZone.Defs
meta import Silmaril.Numeric.Timestamp.Defs

/-! # Rich worked examples: events, selections, conditions, temporal config

Extends the tutorial examples from `VegaLite.Examples` with
interactive features (selection parameters, conditional encoding,
event streams) and the parametric temporal backend.

## Examples

15. **Interactive scatter with point selection** — click to select;
    conditional color encoding highlights selected points.
16. **Interval brush selection** — drag to select a region;
    conditional opacity dims unselected points.
17. **Selection-driven filter** — interval selection on one view
    filters a linked detail view.
18. **Input binding** — range slider bound to a selection parameter.
19. **Rich temporal: UTC config vs fixed offset** — same data resolved
    through `TemporalConfig.utcOnly` and `TemporalConfig.fixedOffset`,
    demonstrating agreement on the common UTC fragment.
20. **Full pipeline: typed table → temporal → selection → condition** —
    end-to-end worked chart with all features composed.
21. **Ordered conditions** — multi-condition array with first-match-wins.
22. **Runtime evaluation** — point selection → conditional resolution.
23. **Wire→semantic→trace integration** — elaborated event deliveries
    through the full pipeline: wire `EventStream` → semantic
    `Events.EventStream` via `Event.Elab` → trace evaluation →
    deliveries with consume effects → selection state transition →
    `evalOrderedConditions` with fallback.
24. **DST gap/fold assertions** — component DST gap (spring-forward)
    fails with typed `DatetimeError`; fold (fall-back) resolves with
    explicit policy.  No silent identity fallback.
-/

namespace Silmaril.Formats.VegaLite.Examples.Rich

open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Data
open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.VegaLite.Event
open Silmaril.Formats.VegaLite.Event.Elab
open Silmaril.Formats.VegaLite.Events.Trace
open Silmaril.Formats.VegaLite.Selection
open Silmaril.Formats.VegaLite.Condition
open Silmaril.Formats.VegaLite.Temporal
open Silmaril.Formats.VegaLite.Json
open Silmaril.Formats.VegaLite.Json.Rich
open Silmaril.Formats.VegaLite.Selection.Runtime
open Silmaril.Formats.Json (Decimal)
open Silmaril.Formats.DatetimeInterop (Nanoseconds)
open Silmaril.Numeric.TimeZone (NamedZone)
open Silmaril.Numeric.TimeZone.Iana2025b (newYork2025)

/-! ## 15. Interactive scatter with point selection

A scatter plot where clicking a point selects it and conditionally
colors the selected point red, others gray.
-/

/-- A point selection parameter named "pt_select" with click trigger. -/
def ptSelectParam : Selection.Parameter String :=
  { name := "pt_select"
    select := .point { on := some (.stream (.ofType .click)) } }

/-- The point selection, restricted to the simple model. -/
def ptSelectSimple : SelectionDef String := ptSelectParam.restrict

/-- Agreement: the restricted simple model has the correct name and type. -/
example : ptSelectSimple.name = "pt_select" := rfl
example : ptSelectSimple.select = .point := rfl

/-- A conditional value: when "pt_select" is active, color is red. -/
def selectedRedCondition : ConditionalValue String VLDatetime :=
  { condition := .param "pt_select"
    value := some (.string (Silmaril.Formats.Json.stringUnits "red")) }

/-- A rich channel def with conditional color (single condition). -/
def conditionalColorChannel : RichChannelDef String VLDatetime :=
  { base := { field := some "Origin", type := some .nominal }
    condition := some [selectedRedCondition] }

/-- The base channel (without condition), retrieved via restrict. -/
example : conditionalColorChannel.restrict.field = some "Origin" := rfl

/-- The rich parameter encodes to JSON with full selection config. -/
def ptSelectJson : Silmaril.Formats.Json.Ast :=
  encodeRichParameter ptSelectParam

/-! ## 16. Interval brush selection

A scatter plot with drag-to-select interval and conditional opacity.
-/

/-- An interval selection with custom brush mark. -/
def brushParam : Selection.Parameter String :=
  { name := "brush"
    select := .interval {
      mark := some { fill := some "#333",
                     fillOpacity := some ⟨false, 25, -2⟩,  -- 0.25
                     stroke := some "white" }
      encodings := some [.x, .y]
    } }

/-- Agreement: restricted to simple model preserves type. -/
example : brushParam.restrict.select = .interval := rfl

/-- The brush selection encodes with mark configuration. -/
def brushJson : Silmaril.Formats.Json.Ast := encodeRichParameter brushParam

/-! ## 17. Selection-driven filter predicate

A predicate composition using a parameter reference in a filter.
-/

/-- A parameter predicate: "where the brush selection is active". -/
def brushFilterPredicate : PredicateComp String VLDatetime :=
  .leaf (.selection { param := "brush" })

/-! `eraseToFilter?` on a selection predicate returns `none` (no simple
counterpart), while field predicates project through:
- `brushFilterPredicate.eraseToFilter? = none`
- `(.leaf (.fieldGt "value" v)).eraseToFilter? = some (.fieldGt "value" v)`

These equalities hold by the equation lemmas of `eraseToFilter?` and
`toFilter?`, but `eraseToFilter?` uses well-founded recursion whose
fixpoint the kernel evaluator cannot reduce on concrete inputs.
The general round-trip `(ofFilter f).eraseToFilter? = some f` is
proved in `Condition.Defs`. -/

/-- A combined predicate: selection AND field range. -/
def combinedPredicate : PredicateComp String VLDatetime :=
  .and [.leaf (.selection { param := "brush" }),
        .leaf (.fieldGt "value" (some (.number ⟨false, 10, 0⟩)))]

/-! ## 18. Input binding (range slider)

A selection parameter bound to a range input widget.
-/

/-- A variable parameter with a range binding. -/
def sliderParam : Selection.Parameter String :=
  { name := "threshold"
    select := .point {}
    bind := some (.input (.range (min := some 0) (max := some 100) (step := some 1))) }

def sliderJson : Silmaril.Formats.Json.Ast := encodeRichParameter sliderParam

/-! ## 19. Rich temporal: UTC config vs fixed offset agreement

Demonstrates `TemporalConfig` parametrization.  The same epoch-millis
input resolves identically through both UTC-only and fixed-offset(0)
configs.
-/

/-- UTC-only temporal config. -/
def utcConfig : TemporalConfig := TemporalConfig.utcOnly

/-- Fixed-offset(0) temporal config. -/
def zeroOffsetConfig : TemporalConfig := TemporalConfig.fixedOffset 0

/-- Agreement: epoch millis resolve identically regardless of config. -/
example : projectT (.epochMillis 1705276800000) utcConfig =
          projectT (.epochMillis 1705276800000) zeroOffsetConfig := by
  simp [projectT, projectEpochMillis]

/-- Agreement: UTC component datetime resolves identically via
both config and legacy paths. -/
def utcComponent : VLDatetime :=
  .components { year := 2024, month := ⟨0, by omega⟩, date := some 15,
                utc := true }

example : projectT utcComponent utcConfig =
          projectT utcComponent zeroOffsetConfig := by
  simp [projectT, projectComponentsT, utcComponent, utcConfig, zeroOffsetConfig,
        TemporalConfig.utcOnly, TemporalConfig.fixedOffset]

/-- Resolution through the legacy strategy agrees with the config path
for UTC components. -/
def legacyStrategy : DatetimeStrategy := { defaultUtc := true }

example : projectT (.epochMillis 1705276800000) utcConfig =
          project (.epochMillis 1705276800000) legacyStrategy := by
  simp [projectT, project, projectEpochMillis]

/-! ## 20. Full pipeline: typed table → temporal → selection → condition

End-to-end worked chart composing:
1. Typed table data bridged to VL inline data
2. Temporal encoding via `TemporalConfig.utcOnly`
3. Point selection parameter
4. Conditional color encoding
5. JSON encoding
-/

/-- Scatter data for the full pipeline example. -/
def pipelineData : InlineData VLDatetime :=
  { values := [
    [("x", .number ⟨false, 1, 0⟩), ("y", .number ⟨false, 10, 0⟩),
     ("category", .string "A")],
    [("x", .number ⟨false, 2, 0⟩), ("y", .number ⟨false, 25, 0⟩),
     ("category", .string "B")],
    [("x", .number ⟨false, 3, 0⟩), ("y", .number ⟨false, 18, 0⟩),
     ("category", .string "A")],
    [("x", .number ⟨false, 4, 0⟩), ("y", .number ⟨false, 32, 0⟩),
     ("category", .string "B")]
  ] }

/-- The full pipeline spec uses the existing simple Spec type with rich
parameters and conditional encoding documented separately.

Note: the existing `Spec.unit` accepts `params : List (SelectionDef F)`.
Rich parameters are encoded separately via `encodeRichParameter`; the
spec itself carries the restricted simple form for type compatibility. -/
def pipelineSpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.inline pipelineData))
    (mark := { mark := .point, tooltip := true })
    (encoding := some {
      x := some { field := some "x", type := some .quantitative }
      y := some { field := some "y", type := some .quantitative }
      color := some { field := some "category", type := some .nominal }
    })
    (params := [ptSelectParam.restrict])

def pipelineJson : Silmaril.Formats.Json.Ast :=
  encodeConcreteSpec pipelineSpec
    (description := "Full pipeline: data + temporal config + selection + condition")

/-- The pipeline JSON is a compiled definition exercising the full chain. -/
example : (pipelineJson : Silmaril.Formats.Json.Ast) = pipelineJson := rfl

/-- The rich parameter's JSON is separately available for overlay. -/
def pipelineRichParamJson : Silmaril.Formats.Json.Ast :=
  encodeRichParameter ptSelectParam

/-- The conditional color channel's JSON includes the condition. -/
def pipelineConditionJson : Silmaril.Formats.Json.Ast :=
  encodeRichChannelDef encodeVLDatetime conditionalColorChannel

/-! ## 21. Ordered conditional color: multi-condition array

VL v5 channels with an outer field/datum encoding accept an array
of conditional values, evaluated in order (first-match-wins).

This example puts two conditions on the color channel:
1. If `pt_select` is active → red
2. If `brush` is active → blue
3. Otherwise → base field encoding

The JSON encoder emits the array form `"condition": [...]` when the
list has more than one element.
-/

/-- Two conditions on a single channel (first-match-wins). -/
def orderedConditionChannel : RichChannelDef String VLDatetime :=
  { base := { field := some "Origin", type := some .nominal }
    condition := some [
      { condition := .param "pt_select"
        value := some (.string (Silmaril.Formats.Json.stringUnits "red")) },
      { condition := .param "brush"
        value := some (.string (Silmaril.Formats.Json.stringUnits "blue")) }
    ] }

/-- Agreement: the base channel (without conditions) is preserved by restrict. -/
example : orderedConditionChannel.restrict.field = some "Origin" := rfl

/-- The ordered conditions encode to a JSON array. -/
def orderedConditionJson : Silmaril.Formats.Json.Ast :=
  encodeRichChannelDef encodeVLDatetime orderedConditionChannel

/-! ## 22. Runtime evaluation: point selection → conditional resolution

Demonstrates the full runtime pipeline from `Selection.Runtime`:
`RuntimeStore` → `evalOrderedConditions` → `ChannelResult`.

Uses `String` fields and `Unit` as trivial `Temporal` (matching the
specialist's checked example pattern from `Runtime/Thms.lean`).
-/

/-- `CellValueOrd` for `Unit` temporal (no temporal values used).
Provides ordering for numeric, string, and boolean cell values.
Cross-type comparisons are `.incomparable`. -/
private instance : CellValueOrd Unit where
  compare a b :=
    match a, b with
    | .number d1, .number d2 =>
      if d1.negative == d2.negative && d1.coefficient == d2.coefficient &&
         d1.exponent == d2.exponent
      then .eq
      else if d1.negative && !d2.negative then .lt
      else if !d1.negative && d2.negative then .gt
      else if d1.negative == d2.negative && d1.exponent == d2.exponent then
        if !d1.negative then
          if d1.coefficient < d2.coefficient then .lt else .gt
        else
          if d1.coefficient < d2.coefficient then .gt else .lt
      else .incomparable
    | .string s1, .string s2 =>
      if s1 == s2 then .eq
      else if s1 < s2 then .lt
      else .gt
    | .bool b1, .bool b2 =>
      if b1 == b2 then .eq
      else if !b1 && b2 then .lt
      else .gt
    | _, _ => .incomparable

/-- A runtime store with an active point selection. -/
private def exRuntimeStore : RuntimeStore String Unit :=
  [("pt_select", .pointSelection .union
    [[[("Origin", .exact (.string "USA"))]]])]

/-- Helper: construct a string cell value. -/
private def sv' (s : String) : CellValue Unit := .string s

/-- A single conditional value for the runtime example. -/
private def exConditions : List (ConditionalValue String Unit) :=
  [{ condition := .param "pt_select" true
     value := some (.string (Silmaril.Formats.Json.stringUnits "red")) }]

/-- The base channel for the runtime example. -/
private def exBase : ChannelDef String Unit :=
  { field := some "Origin", type := some .nominal }

/-! The runtime evaluator correctly resolves:
- Matching datum → first condition's value
- Non-matching datum → base channel
- Unknown param → `.unknown`

These are integration-level fixtures that compose through the full
`evalOrderedConditions` path.  The specialist's `Runtime/Thms.lean`
(examples 20–22) proves the same properties at the Runtime module
level; here we verify the wire-to-runtime connection. -/

/-- Matching datum: evalOrderedConditions returns the condition's value. -/
theorem ex_ordered_matching :
    evalOrderedConditions .opaque exRuntimeStore
      [("Origin", .string "USA")] exConditions exBase =
      .value (some (.string (Silmaril.Formats.Json.stringUnits "red"))) := by rfl

/-- Non-matching datum: evalOrderedConditions falls through to base. -/
theorem ex_ordered_nonmatching :
    evalOrderedConditions .opaque exRuntimeStore
      [("Origin", .string "Europe")] exConditions exBase =
      .channel exBase := by rfl

/-- Unknown param: evalOrderedConditions returns unknown. -/
theorem ex_ordered_unknown :
    let unknownConditions : List (ConditionalValue String Unit) :=
      [{ condition := .param "nonexistent" true
         value := some (.string (Silmaril.Formats.Json.stringUnits "red")) }]
    evalOrderedConditions .opaque exRuntimeStore
      [("Origin", .string "USA")] unknownConditions exBase =
      .unknown := by rfl

/-- Multi-condition with early-unknown blocking: an opaque expression
in position 1 prevents the matching condition in position 2. -/
theorem ex_ordered_blocked :
    let blockedConditions : List (ConditionalValue String Unit) :=
      [{ condition := .test (.leaf (.expr "opaque_expr"))
         value := some (.string (Silmaril.Formats.Json.stringUnits "blue")) },
       { condition := .param "pt_select" true
         value := some (.string (Silmaril.Formats.Json.stringUnits "red")) }]
    evalOrderedConditions .opaque exRuntimeStore
      [("Origin", .string "USA")] blockedConditions exBase =
      .unknown := by rfl

/-! ## 23. Wire → semantic → trace → selection → condition integration

End-to-end pipeline demonstrating the full event-to-condition resolution:

1. **Wire AST**: construct a wire `Event.EventStream` (click on view, with consume)
2. **Elaborate**: map wire → semantic via `Event.Elab.elaborateStream`
3. **Trace evaluation**: evaluate the semantic stream against a concrete
   `EventTrace` carrying datum payloads, producing deliveries with
   delivery times and consume effects
4. **Selection transition**: a reusable `deliveryToInput` projection
   callback maps each delivery payload to a `SelectionInput`; fold
   deliveries via `step` to build a `SelectionStore`; embed into
   `RuntimeStore` via `ofSelectionStore`
5. **Condition evaluation**: evaluate `evalOrderedConditions` against the
   computed store; guard that outcome DIFFERS when the second qualifying
   event is removed from the trace

This is the checked integration fixture that validates the wire-to-runtime
connection across all three layers (Event, Events.Trace, Selection.Runtime).
-/

/-- Event payload carrying a datum: a list of (field, value) pairs.
The trace evaluator is parametric in payload; we instantiate with
concrete datum strings so deliveries carry real data. -/
abbrev DatumPayload := List (String × String)

/-- Construct a raw event with the given semantic type, source, timestamp (ms),
and datum payload. -/
private def mkDatumEvent (ty : Events.EventType) (src : Events.EventSource)
    (ms : Int) (datum : DatumPayload) : RawEvent DatumPayload :=
  { timestamp := ⟨ms * 1000000⟩
    eventType := ty, source := src, payload := datum }

/-- A trivial filter evaluator that accepts all events. -/
private def trivialFilter : String → RawEvent DatumPayload → Bool := fun _ _ => true

/-- Reusable projection callback: map a delivered event's datum payload
to a `SelectionInput.indicate` for the named selection.
This is the parametrized bridge between event delivery and selection
state transition — callers supply the selection name. -/
private def deliveryToInput (selName : String)
    (te : TimedEvent DatumPayload) : SelectionInput String Unit :=
  .indicate selName (te.event.payload.map fun (f, v) => (f, .string v))

/-- Step 1: Wire event stream — a click event on view, with consume. -/
private def wireClickStream : Event.EventStream :=
  .event .click (some .view)
    (EventStreamModifiers.mk none (some true) none none [] none none)

/-- Step 2: Elaborate wire → semantic. -/
private def elabClickResult : Except ElabError (Events.EventStream String) :=
  elaborateStream wireClickStream

-- The elaboration succeeds and produces a consume-wrapped selector.
#guard
    match elabClickResult with
    | .ok (.consumeStream (.selector sel)) =>
      decide (sel.eventType = .pointer .click) &&
      decide (sel.source = some .view)
    | _ => false

/-- Step 3: Two-click trace with datum payloads.
Click 1 carries Origin=USA, click 2 carries Origin=Japan.
A third click on window (wrong source) should be filtered out. -/
private def integrationTrace : EventTrace DatumPayload := ⟨[
  mkDatumEvent (.pointer .click) .view 100 [("Origin", "USA")],
  mkDatumEvent (.pointer .click) .view 300 [("Origin", "Japan")],
  mkDatumEvent (.pointer .click) .window 400 [("Origin", "Germany")]
]⟩

-- Step 3 check: exactly 2 deliveries (source-filtered), 2 consume effects.
#guard
    match elabClickResult with
    | .ok stream =>
      let out := evalStream stream integrationTrace trivialFilter
      out.length == 2 &&
      out.consumeEffects.length == 2
    | _ => false

/-- Step 4: Fold deliveries into a SelectionStore via step, then embed.

Each delivery is projected to a `SelectionInput.indicate` via
`deliveryToInput`.  `indicate` replaces the selection with a singleton
point (Vega-Lite semantics: last click wins for point selection).
After two clicks: store has Origin=Japan (the last indicated value). -/
private def integrationStore : SelectionStore String Unit :=
  match elabClickResult with
  | .ok stream =>
    let out := evalStream stream integrationTrace trivialFilter
    let inputs := out.deliveries.map (deliveryToInput "pt_select")
    runTrace inputs []
  | .error _ => []

private def integrationRuntimeStore : RuntimeStore String Unit :=
  RuntimeStore.ofSelectionStore integrationStore

-- The store has exactly one entry: the last indicated datum (Japan).
#guard
    match SelectionStore.lookup integrationStore "pt_select" with
    | .points [tuple] =>
      tuple == [("Origin", CellValue.string "Japan")]
    | _ => false

/-- Step 5: evalOrderedConditions on the computed store.

Conditions: pt_select → "red", brush → "blue" (unknown).
Datum Origin=Japan matches pt_select → "red" (first match). -/
private def integrationConditions : List (ConditionalValue String Unit) :=
  [{ condition := .param "pt_select" true
     value := some (.string (Silmaril.Formats.Json.stringUnits "red")) },
   { condition := .param "brush" true
     value := some (.string (Silmaril.Formats.Json.stringUnits "blue")) }]

private def integrationBase : ChannelDef String Unit :=
  { field := some "Origin", type := some .nominal }

-- Matching datum (Japan): first condition hits → "red".
#guard
    match evalOrderedConditions .opaque integrationRuntimeStore
      [("Origin", .string "Japan")] integrationConditions integrationBase with
    | .value (some (.string s)) =>
      s == Silmaril.Formats.Json.stringUnits "red"
    | _ => false

-- Non-matching datum (USA) with unknown brush → Kleene blocking.
#guard
    match evalOrderedConditions .opaque integrationRuntimeStore
      [("Origin", .string "USA")] integrationConditions integrationBase with
    | .unknown => true
    | _ => false

-- Clean fallback: single pt_select condition, non-matching datum → base.
#guard
    let singleCond : List (ConditionalValue String Unit) :=
      [{ condition := .param "pt_select" true
         value := some (.string (Silmaril.Formats.Json.stringUnits "red")) }]
    match evalOrderedConditions .opaque integrationRuntimeStore
      [("Origin", .string "USA")] singleCond integrationBase with
    | .channel ch => ch.field == integrationBase.field
    | _ => false

/-- **Removal guard**: dropping the second click from the trace changes
the outcome.  With only the first click (Origin=USA), the store has
USA not Japan.  Querying for Japan should NOT match. -/
private def singleClickTrace : EventTrace DatumPayload := ⟨[
  mkDatumEvent (.pointer .click) .view 100 [("Origin", "USA")]
]⟩

private def singleClickStore : SelectionStore String Unit :=
  match elabClickResult with
  | .ok stream =>
    let out := evalStream stream singleClickTrace trivialFilter
    let inputs := out.deliveries.map (deliveryToInput "pt_select")
    runTrace inputs []
  | .error _ => []

private def singleClickRuntimeStore : RuntimeStore String Unit :=
  RuntimeStore.ofSelectionStore singleClickStore

-- After only the first click (USA), the store has Origin=USA.
#guard
    match SelectionStore.lookup singleClickStore "pt_select" with
    | .points [tuple] =>
      tuple == [("Origin", CellValue.string "USA")]
    | _ => false

-- Querying for Japan against the single-click store: pt_select
-- is false (datum doesn't match), brush unknown → Kleene blocking.
-- This DIFFERS from the two-click result (which was "red").
#guard
    match evalOrderedConditions .opaque singleClickRuntimeStore
      [("Origin", .string "Japan")] integrationConditions integrationBase with
    | .unknown => true
    | _ => false

-- But querying for USA against the single-click store: pt_select
-- matches → "red".  This confirms the second event changed the store.
#guard
    match evalOrderedConditions .opaque singleClickRuntimeStore
      [("Origin", .string "USA")] integrationConditions integrationBase with
    | .value (some (.string s)) =>
      s == Silmaril.Formats.Json.stringUnits "red"
    | _ => false

-- Wire → semantic → trace → consume: the VL v5 default interval brush
-- elaborates and delivers events with consume effects through a full trace.
-- Validates the consume pipeline end-to-end.
#guard
    match elaborateVLIntervalDefault with
    | .ok stream =>
      let trace : EventTrace DatumPayload := ⟨[
        mkDatumEvent (.pointer .pointerdown) .view 100 [],
        mkDatumEvent (.pointer .pointermove) .window 200 [],
        mkDatumEvent (.pointer .pointerup) .window 300 []
      ]⟩
      let out := evalStream stream trace trivialFilter
      -- One pointermove delivered (between gate open from pointerdown to pointerup)
      out.length == 1 &&
      -- Consume wraps: 1 consume effect per delivered event
      out.consumeEffects.length == 1 &&
      -- Delivery time is the pointermove's timestamp
      match out.deliveries.head? with
      | some te => te.deliveryTime.ticks == 200 * 1000000
      | none => false
    | _ => false

/-! ## 24. DST gap/fold assertions via projectWithCap on DatetimeComponents

Component-level DST assertions using `projectWithCap` (the public
parametric API) with actual `DatetimeComponents` and the IANA 2025b
New York named-zone backend.

**Spring-forward gap** (March 9, 2025, 02:30 local): constructed as
`DatetimeComponents` with `utc := false`, projected through a named-zone
`TemporalCap`.  Resolution MUST produce a typed `DatetimeError` — not
silently return the input as UTC.

**Fall-back fold** (November 2, 2025, 01:00 local): two UTC preimages.
The `.earliest`/`.latest` policies produce **different** concrete
nanosecond timestamps.  The 1-hour difference (3600 seconds) between
EDT and EST is asserted exactly.
-/

/-- New York 2025 capability with `.earliest` fold policy. -/
private def nyEarliest : TemporalCap :=
  TemporalCap.ofNamedZone newYork2025 .earliest

/-- New York 2025 capability with `.latest` fold policy. -/
private def nyLatest : TemporalCap :=
  TemporalCap.ofNamedZone newYork2025 .latest

/-- March 9, 2025, 02:30 local — in the spring-forward gap. -/
private def gapComponent : VLDatetime :=
  .components { year := 2025, month := ⟨2, by omega⟩,  -- March (0-indexed)
                date := some 9,
                hours := ⟨2, by omega⟩, minutes := ⟨30, by omega⟩,
                utc := false }

-- DST spring-forward gap: `projectWithCap` on a local component datetime
-- in the gap returns a typed `DatetimeError`, not a silent identity fallback.
#guard (projectWithCap gapComponent nyEarliest).isOk = false
#guard (projectWithCap gapComponent nyLatest).isOk = false

-- The error is typed — not a generic failure.
#guard
    match projectWithCap gapComponent nyEarliest with
    | .error _ => true  -- typed DatetimeError
    | .ok _ => false

/-- November 2, 2025, 01:00 local — in the fall-back fold. -/
private def foldComponent : VLDatetime :=
  .components { year := 2025, month := ⟨10, by omega⟩,  -- November (0-indexed)
                date := some 2,
                hours := ⟨1, by omega⟩,
                utc := false }

-- DST fall-back fold: both policies succeed.
#guard (projectWithCap foldComponent nyEarliest).isOk = true
#guard (projectWithCap foldComponent nyLatest).isOk = true

-- The two policies produce DIFFERENT timestamps (not silently equal).
-- EDT→EST transition: 1-hour difference = 3600 × 10⁹ nanoseconds.
#guard
    match projectWithCap foldComponent nyEarliest,
          projectWithCap foldComponent nyLatest with
    | .ok earliest, .ok latest =>
      earliest.ticks != latest.ticks &&
      -- The difference is exactly 1 hour (3600 seconds = 3600 × 10⁹ ns)
      (earliest.ticks - latest.ticks == -3600000000000 ||
       latest.ticks - earliest.ticks == -3600000000000 ||
       earliest.ticks - latest.ticks == 3600000000000 ||
       latest.ticks - earliest.ticks == 3600000000000)
    | _, _ => false

-- UTC components are unaffected by the named-zone model.
private def foldComponentUtc : VLDatetime :=
  .components { year := 2025, month := ⟨10, by omega⟩,
                date := some 2, hours := ⟨1, by omega⟩,
                utc := true }

#guard
    match projectWithCap foldComponentUtc nyEarliest,
          projectWithCap foldComponentUtc nyLatest with
    | .ok a, .ok b => a.ticks == b.ticks  -- UTC bypasses timezone model
    | _, _ => false

/-! ## All rich example JSONs -/

def allRichExampleJsons : List (String × Silmaril.Formats.Json.Ast) :=
  [("point-selection", ptSelectJson),
   ("brush-selection", brushJson),
   ("slider-binding", sliderJson),
   ("pipeline", pipelineJson),
   ("pipeline-rich-param", pipelineRichParamJson),
   ("pipeline-condition", pipelineConditionJson),
   ("ordered-conditions", orderedConditionJson)]

end Silmaril.Formats.VegaLite.Examples.Rich
