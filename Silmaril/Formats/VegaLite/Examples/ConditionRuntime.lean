module

import Silmaril.Formats.VegaLite.Json.Rich
import Silmaril.Formats.VegaLite.Condition.Defs

/-! # Conditional encoding: field/datum forms, wire validation, encoding structure

Checked examples for the VL v5.21.0 conditional encoding forms:
1. **Value conditional** (existing) — field base + value condition
2. **Field conditional** (new) — value base + field condition
3. **Datum conditional** (new) — value base + datum condition
4. **Channel-aware validation** — explicit rejection of invalid combos
5. **Embedding agreement** — `FullChannelDef.ofRich` preserves encoding

## Verification approach

Encoding tests verify structural agreement between encoders (the full
encoder delegates to the right component encoder for each form) rather
than inspecting the JSON AST internals, because `RawSyn.ofEntries` /
`toEntries` do not reduce definitionally in the kernel.

## Coverage disclaimer

These examples verify specific concrete scenarios.  They do not
constitute full case coverage for all channel/condition combinations.
-/

namespace Silmaril.Formats.VegaLite.Examples.ConditionRuntime

open Silmaril.Formats.Json
open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Condition
open Silmaril.Formats.VegaLite.Selection
open Silmaril.Formats.VegaLite.Json
open Silmaril.Formats.VegaLite.Json.Rich

/-! ## Helpers -/

/-- Trivial temporal encoder (not needed for these examples). -/
private def encTemporal : Unit → Ast := fun _ => jsonNull

/-! ## Example 1: Value conditional — field base + value condition

The existing `RichChannelDef` form: `{field: "Origin", type: "nominal",
condition: {param: "sel1", value: "red"}}`. -/

/-- A field-based color channel with a single value condition. -/
private def ex1_richChannelDef : RichChannelDef String Unit :=
  { base := { field := some "Origin", type := some .nominal }
    condition := some [
      { condition := .param "sel1"
        value := some (.string (stringUnits "red")) }
    ] }

/-- The same encoding through `FullChannelDef.ofRich` and
`encodeFullChannelDef`. -/
private def ex1_fullChannelDef : FullChannelDef String Unit :=
  .ofRich ex1_richChannelDef

/-- **Embedding agreement:** encoding through the full encoder on the
embedded `FullChannelDef` produces the same JSON as encoding the
original `RichChannelDef` directly. -/
theorem ex1_embedding_agreement :
    encodeFullChannelDef encTemporal ex1_fullChannelDef =
    encodeRichChannelDef encTemporal ex1_richChannelDef := by rfl

/-! ## Example 2: Field conditional — value base + field condition

VL v5 JSON: `{value: "grey", condition: {param: "sel1", field: "Origin",
type: "nominal"}}` -/

/-- A value-based color channel with a field condition: when sel1 is active,
use the Origin field encoding; otherwise use the constant "grey". -/
private def ex2_fullChannelDef : FullChannelDef String Unit :=
  .valueWithField (some (.string (stringUnits "grey")))
    { condition := .param "sel1"
      encoding := { field := some "Origin", type := some .nominal } }

/-- The field conditional encoder produces a `jsonObject` with `value`
and `condition` entries, where `condition` is the field conditional. -/
theorem ex2_encoding_structure :
    encodeFullChannelDef encTemporal ex2_fullChannelDef =
    jsonObject [
      ("value", some (encodeScalarValue (some (.string (stringUnits "grey"))))),
      ("condition", some (encodeFieldConditionalValue encTemporal
        { condition := .param "sel1"
          encoding := { field := some "Origin", type := some .nominal } }))] := by
  rfl

/-- This form cannot be projected back to `RichChannelDef` (which only
supports value conditions). -/
theorem ex2_cannot_project_to_rich :
    ex2_fullChannelDef.toRich? = none := by rfl

/-! ## Example 3: Datum conditional — value base + datum condition

VL v5 JSON: `{value: 0, condition: {test: "datum.x > 50", datum: 100}}` -/

/-- A value-based y channel with a datum condition: when the predicate is true,
use datum 100 (in data space, goes through the scale); otherwise use value 0. -/
private def ex3_fullChannelDef : FullChannelDef String Unit :=
  .valueWithDatum
    (some (.number { negative := false, coefficient := 0, exponent := 0 }))
    { condition := .test (.leaf (.expr "datum.x > 50"))
      datum := some (.number { negative := false, coefficient := 100, exponent := 0 }) }

/-- The datum conditional encoder produces a `jsonObject` with `value`
and `condition` entries, where `condition` is the datum conditional. -/
theorem ex3_encoding_structure :
    encodeFullChannelDef encTemporal ex3_fullChannelDef =
      jsonObject [
        ("value", some (encodeScalarValue
          (some (.number { negative := false, coefficient := 0, exponent := 0 })))),
        ("condition", some (encodeDatumConditionalValue encTemporal
          { condition := .test (.leaf (.expr "datum.x > 50"))
            datum := some (.number { negative := false, coefficient := 100, exponent := 0 }) }))] := by
  rfl

/-- Datum conditional also cannot be projected to `RichChannelDef`. -/
theorem ex3_cannot_project_to_rich :
    ex3_fullChannelDef.toRich? = none := by rfl

/-! ## Example 4: Field base + ordered value conditions (array form)

VL v5 JSON: `{field: "Origin", type: "nominal", condition: [
  {param: "sel1", value: "red"}, {param: "sel2", value: "blue"}
]}` -/

/-- A field base with two value conditions (first-match-wins). -/
private def ex4_fullChannelDef : FullChannelDef String Unit :=
  .fieldBase
    { field := some "Origin", type := some .nominal }
    [{ condition := .param "sel1"
       value := some (.string (stringUnits "red")) },
     { condition := .param "sel2"
       value := some (.string (stringUnits "blue")) }]

/-- The `.fieldBase` encoding delegates to `encodeRichChannelDef` with
the conditions wrapped as `some`. This is the key structural agreement
between the new unified type and the existing encoder. -/
theorem ex4_encoding_agreement :
    encodeFullChannelDef encTemporal ex4_fullChannelDef =
    encodeRichChannelDef encTemporal
      { base := { field := some "Origin", type := some .nominal }
        condition := some
          [{ condition := .param "sel1"
             value := some (.string (stringUnits "red")) },
           { condition := .param "sel2"
             value := some (.string (stringUnits "blue")) }] } := by
  rfl

/-- This form projects back to `RichChannelDef` (value conditions). -/
theorem ex4_projects_to_rich :
    ex4_fullChannelDef.toRich?.isSome = true := by rfl

/-! ## Example 5: Explicit rejection of invalid forms

The `validateConditional` function rejects invalid outer+condition
combinations with an explicit error message. -/

/-- **INVALID:** field base + field condition.
A field-based encoding cannot have a field conditional branch. -/
theorem ex5_field_base_field_condition_rejected :
    let base : ChannelDef String Unit :=
      { field := some "Origin", type := some .nominal }
    let branch : ConditionalBranch String Unit :=
      .fieldDef { condition := .param "sel1"
                  encoding := { field := some "Species", type := some .nominal } }
    validateConditional base branch =
      .invalid "field base cannot have field condition" := by rfl

/-- **INVALID:** field base + datum condition.
A field-based encoding cannot have a datum conditional branch. -/
theorem ex5_field_base_datum_condition_rejected :
    let base : ChannelDef String Unit :=
      { field := some "Origin", type := some .nominal }
    let branch : ConditionalBranch String Unit :=
      .datumDef { condition := .param "sel1"
                  datum := some (.number { negative := false, coefficient := 50, exponent := 0 }) }
    validateConditional base branch =
      .invalid "field base cannot have datum condition" := by rfl

/-- **INVALID:** value base + value condition.
A value-based encoding cannot have value conditions (use field base for that). -/
theorem ex5_value_base_value_condition_rejected :
    let base : ChannelDef String Unit :=
      { value := some (some (Atom.string (stringUnits "grey"))) }
    let branch : ConditionalBranch String Unit :=
      .value { condition := .param "sel1"
               value := some (.string (stringUnits "red")) }
    validateConditional base branch =
      .invalid "value base cannot have value conditions; use field base" := by rfl

/-- **VALID:** field base + value condition → `.ok`. -/
theorem ex5_field_base_value_condition_accepted :
    let base : ChannelDef String Unit :=
      { field := some "Origin", type := some .nominal }
    let cv : ConditionalValue String Unit :=
      { condition := .param "sel1"
        value := some (.string (stringUnits "red")) }
    ∃ ch, validateConditional base (.value cv) = .ok ch :=
  ⟨_, rfl⟩

/-- **VALID:** value base + field condition → `.ok`. -/
theorem ex5_value_base_field_condition_accepted :
    let base : ChannelDef String Unit :=
      { value := some (some (Atom.string (stringUnits "grey"))) }
    let fcv : FieldConditionalValue String Unit :=
      { condition := .param "sel1"
        encoding := { field := some "Origin", type := some .nominal } }
    ∃ ch, validateConditional base (.fieldDef fcv) = .ok ch :=
  ⟨_, rfl⟩

/-- **VALID:** value base + datum condition → `.ok`. -/
theorem ex5_value_base_datum_condition_accepted :
    let base : ChannelDef String Unit :=
      { value := some (some (Atom.string (stringUnits "grey"))) }
    let dcv : DatumConditionalValue String Unit :=
      { condition := .param "sel1"
        datum := some (.number { negative := false, coefficient := 100, exponent := 0 }) }
    ∃ ch, validateConditional base (.datumDef dcv) = .ok ch :=
  ⟨_, rfl⟩

/-! ## Example 6: Embedding round-trip

`FullChannelDef.ofRich` and `FullChannelDef.toRich?` form a
section-retraction on the value-conditional fragment. -/

/-- Round-trip: embed then project back recovers the original. -/
theorem ex6_roundtrip :
    let rch : RichChannelDef String Unit :=
      { base := { field := some "Origin", type := some .nominal }
        condition := some [
          { condition := .param "sel1"
            value := some (.string (stringUnits "red")) }
        ] }
    (FullChannelDef.ofRich rch).toRich? = some rch := by rfl

/-- A `RichChannelDef` with no conditions round-trips through
`.fieldBase` with empty list, which projects back with
`condition = none`. -/
theorem ex6_no_condition_roundtrip :
    let rch : RichChannelDef String Unit :=
      { base := { field := some "Origin", type := some .nominal }
        condition := none }
    (FullChannelDef.ofRich rch).toRich? =
      some { base := { field := some "Origin", type := some .nominal }
             condition := none } := by rfl

/-! ## Example 7: Plain value encoding

A plain value channel with no condition. -/

/-- Plain value encoding produces the expected structure:
`jsonObject [("value", some (encodeScalarValue ...))]`. -/
theorem ex7_plain_value_shape :
    let v := some (Atom.string (stringUnits "grey"))
    encodeFullChannelDef encTemporal (.valuePlain v) =
      jsonObject [("value", some (encodeScalarValue v))] := by
  rfl

/-- Plain value projects to `RichChannelDef`. -/
theorem ex7_plain_projects :
    let fch : FullChannelDef String Unit :=
      .valuePlain (some (Atom.string (stringUnits "grey")))
    fch.toRich?.isSome = true := by rfl

/-! ## Example 8: Classifier agrees with ChannelDef structure

The `classifyOuter` function correctly classifies field-based vs
value-based channel definitions. -/

/-- A channel with `field` set is classified as `.fieldBased`. -/
theorem ex8_field_classified :
    classifyOuter ({ field := some "Origin", type := some .nominal } : ChannelDef String Unit)
      = .fieldBased := by rfl

/-- A channel with only `value` set is classified as `.valueBased`. -/
theorem ex8_value_classified :
    classifyOuter ({ value := some (some (Atom.string (stringUnits "grey"))) } : ChannelDef String Unit)
      = .valueBased := by rfl

end Silmaril.Formats.VegaLite.Examples.ConditionRuntime
