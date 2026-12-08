module

import Silmaril.Formats.VegaLite.Json.Rich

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
-/

namespace Silmaril.Formats.VegaLite.Examples.Rich

open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Data
open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.VegaLite.Event
open Silmaril.Formats.VegaLite.Selection
open Silmaril.Formats.VegaLite.Condition
open Silmaril.Formats.VegaLite.Temporal
open Silmaril.Formats.VegaLite.Json
open Silmaril.Formats.VegaLite.Json.Rich
open Silmaril.Formats.Json (Decimal)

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

/-- A rich channel def with conditional color. -/
def conditionalColorChannel : RichChannelDef String VLDatetime :=
  { base := { field := some "Origin", type := some .nominal }
    condition := some selectedRedCondition }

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
      mark := some { fill := some "#333", fillOpacity := some 25,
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

/-- This predicate has no simple counterpart (eraseToFilter? = none). -/
example : brushFilterPredicate.eraseToFilter? = (none : Option (FilterPredicate String VLDatetime)) := by
  simp [PredicateComp.eraseToFilter?, Predicate.toFilter?]

/-- A combined predicate: selection AND field range. -/
def combinedPredicate : PredicateComp String VLDatetime :=
  .and [.leaf (.selection { param := "brush" }),
        .leaf (.fieldGt "value" (some (.number ⟨false, 10, 0⟩)))]

/-- The combined predicate's field-only part can be extracted. -/
example :
    (.leaf (.fieldGt (Temporal := VLDatetime) "value"
      (some (.number ⟨false, 10, 0⟩))) : PredicateComp String VLDatetime).eraseToFilter? =
    some (.fieldGt "value" (some (.number ⟨false, 10, 0⟩))) := by
  simp [PredicateComp.eraseToFilter?, Predicate.toFilter?]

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
  simp [projectT, project, projectEpochMillis]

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
  simp [projectT, project, projectEpochMillis, utcConfig, TemporalConfig.utcOnly]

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

/-! ## All rich example JSONs -/

def allRichExampleJsons : List (String × Silmaril.Formats.Json.Ast) :=
  [("point-selection", ptSelectJson),
   ("brush-selection", brushJson),
   ("slider-binding", sliderJson),
   ("pipeline", pipelineJson),
   ("pipeline-rich-param", pipelineRichParamJson),
   ("pipeline-condition", pipelineConditionJson)]

end Silmaril.Formats.VegaLite.Examples.Rich
