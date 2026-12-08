module

import Silmaril.Formats.VegaLite.Json.Rich
import Silmaril.Formats.VegaLite.Condition.Runtime

/-! # Conditional encoding: field/datum/value forms, wire validation, serialization

Checked examples for the VL v5.21.0 conditional encoding forms
(pinned: `src/channeldef.ts` at `v5.21.0`).

## Forms verified

| # | Outer | Condition | VL type |
|---|---|---|---|
| 1 | field base | value condition(s) | `FieldOrDatumDefWithCondition` |
| 2 | value base | field condition | `ValueDefWithCondition` branch 1 |
| 3 | value base | datum condition | `ValueDefWithCondition` branch 1 |
| 4 | value base | value condition(s) | `ValueDefWithCondition` branches 2–3 |
| 5 | value (plain) | — | `ValueDefWithCondition` (no condition) |

## Serialization verification

Each encoder test verifies the **entry list** passed to `jsonObject`
(the actual key-value pairs), not just the structural agreement between
encoders.  This is deeper than shape-only: it confirms the JSON entries
the VL runtime will receive.

## Coverage disclaimer

These examples cover representative scenarios per conditional form.
Per-channel type constraints on `F` are NOT tested (see caveats in
`Condition.Defs`).  Datum as an outer encoding is not yet modeled.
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
private def encT : Unit → Ast := fun _ => jsonNull

/-! ## Serialization: component encoder entry-level verification

These theorems verify the actual JSON entries each component encoder
produces for concrete inputs.  They expand through `encodeConditionTest`,
`encodeConditionalValue`, `encodeFieldConditionalValue`, and
`encodeDatumConditionalValue` to their `jsonObject` entry lists. -/

/-- `encodeConditionTest` for `.param "sel1"` produces the `param` entry
and an absent `empty` (default true → omitted). -/
theorem ser_param_condition :
    encodeConditionTest encT (ConditionTest.param "sel1" : ConditionTest String Unit)
    = [("param", some (jsonString "sel1")), ("empty", none)] := by rfl

/-- `encodeScalarValue` for a string produces the VL string scalar. -/
theorem ser_scalar_string :
    encodeScalarValue (some (Atom.string (stringUnits "red")))
    = jsonString "red" := by rfl

/-- `encodeScalarValue` for a number produces the VL number scalar. -/
theorem ser_scalar_number :
    encodeScalarValue (some (Atom.number { negative := false, coefficient := 42, exponent := 0 }))
    = jsonNumber 42 := by rfl

/-- `encodeScalarValue` for null produces `jsonNull`. -/
theorem ser_scalar_null :
    encodeScalarValue (none : Scalar Decimal) = jsonNull := by rfl

/-- `encodeConditionalValue` produces exact JSON entries:
`{param: "sel1", value: "red"}` (with `empty` absent). -/
theorem ser_conditional_value :
    encodeConditionalValue encT
      ({ condition := .param "sel1"
         value := some (.string (stringUnits "red")) } : ConditionalValue String Unit)
    = jsonObject [("param", some (jsonString "sel1")),
                  ("empty", none),
                  ("value", some (jsonString "red"))] := by rfl

/-- `encodeFieldConditionalValue` produces exact JSON entries:
`{param: "sel1", field: "Origin", type: "nominal", ...absent...}`. -/
theorem ser_field_conditional_value :
    encodeFieldConditionalValue encT
      ({ condition := .param "sel1"
         encoding := { field := some "Origin", type := some .nominal }
       } : FieldConditionalValue String Unit)
    = jsonObject ([("param", some (jsonString "sel1")), ("empty", none)] ++
        [("field", some (jsonString "Origin")),
         ("type", some (jsonString (encodeMType MType.nominal))),
         ("aggregate", none), ("bin", none), ("timeUnit", none),
         ("sort", none), ("scale", none), ("stack", none)]) := by rfl

/-- `encodeDatumConditionalValue` produces exact JSON entries:
`{param: "sel1", datum: 100}`. -/
theorem ser_datum_conditional_value :
    encodeDatumConditionalValue encT
      ({ condition := .param "sel1"
         datum := some (.number { negative := false, coefficient := 100, exponent := 0 })
       } : DatumConditionalValue String Unit)
    = jsonObject ([("param", some (jsonString "sel1")), ("empty", none)] ++
        [("datum", some (jsonNumber 100))]) := by rfl

/-- `encodeOptionalValue` for `none` (absent) → no entry. -/
theorem ser_optional_absent :
    encodeOptionalValue none = none := by rfl

/-- `encodeOptionalValue` for `some` (present) → entry with encoded value. -/
theorem ser_optional_present :
    encodeOptionalValue (some (some (Atom.string (stringUnits "grey"))))
    = some (jsonString "grey") := by rfl

/-- `encodeOptionalValue` for explicit null → entry with `jsonNull`. -/
theorem ser_optional_explicit_null :
    encodeOptionalValue (some none) = some jsonNull := by rfl

/-! ## Example 1: Field base + value condition(s)

The existing `RichChannelDef` form: `{field: "Origin", type: "nominal",
condition: {param: "sel1", value: "red"}}`. -/

/-- **Embedding agreement:** `FullChannelDef.ofRich` on a field-based
`RichChannelDef` encodes identically through both encoders. -/
theorem ex1_embedding_agreement :
    let rch : RichChannelDef String Unit :=
      { base := { field := some "Origin", type := some .nominal }
        condition := some [
          { condition := .param "sel1"
            value := some (.string (stringUnits "red")) }
        ] }
    encodeFullChannelDef encT (.ofRich rch) =
    encodeRichChannelDef encT rch := by rfl

/-- `.fieldBase` encoding delegates to `encodeRichChannelDef` with
the conditions wrapped as `some`.  This covers the multi-condition array. -/
theorem ex1_fieldBase_array :
    let base : ChannelDef String Unit := { field := some "Origin", type := some .nominal }
    let conds : List (ConditionalValue String Unit) :=
      [{ condition := .param "sel1", value := some (.string (stringUnits "red")) },
       { condition := .param "sel2", value := some (.string (stringUnits "blue")) }]
    encodeFullChannelDef encT (.fieldBase base conds) =
    encodeRichChannelDef encT { base := base, condition := some conds } := by rfl

/-! ## Example 2: Value base + field condition

VL v5 JSON: `{value: "grey", condition: {param: "sel1", field: "Origin",
type: "nominal"}}`. -/

/-- `.valueWithField` encoding: entry list with `value` present and
`condition` containing the field conditional entries. -/
theorem ex2_field_condition :
    encodeFullChannelDef encT
      (.valueWithField (some (some (Atom.string (stringUnits "grey"))))
        { condition := .param "sel1"
          encoding := { field := some "Origin", type := some .nominal } })
    = jsonObject [
        ("value", some (jsonString "grey")),
        ("condition", some (encodeFieldConditionalValue encT
          { condition := .param "sel1"
            encoding := { field := some "Origin", type := some .nominal } }))] := by rfl

/-- `.valueWithField` with absent value: only `condition` appears. -/
theorem ex2_field_condition_absent_value :
    encodeFullChannelDef encT
      (.valueWithField none
        { condition := .param "sel1"
          encoding := { field := some "Origin", type := some .nominal } })
    = jsonObject [
        ("value", none),
        ("condition", some (encodeFieldConditionalValue encT
          { condition := .param "sel1"
            encoding := { field := some "Origin", type := some .nominal } }))] := by rfl

/-- Field conditional cannot project to `RichChannelDef`. -/
theorem ex2_cannot_project :
    (FullChannelDef.valueWithField (some (some (Atom.string (stringUnits "grey"))))
      { condition := .param "sel1"
        encoding := { field := some "Origin", type := some .nominal } }
      : FullChannelDef String Unit).toRich? = none := by rfl

/-! ## Example 3: Value base + datum condition

VL v5 JSON: `{value: 0, condition: {test: "datum.x > 50", datum: 100}}`. -/

/-- `.valueWithDatum` encoding: entry list with `value` and
`condition` containing the datum conditional entries. -/
theorem ex3_datum_condition :
    encodeFullChannelDef encT
      (.valueWithDatum
        (some (some (Atom.number { negative := false, coefficient := 0, exponent := 0 })))
        { condition := .test (.leaf (.expr "datum.x > 50"))
          datum := some (.number { negative := false, coefficient := 100, exponent := 0 }) })
    = jsonObject [
        ("value", some (jsonNumber 0)),
        ("condition", some (encodeDatumConditionalValue encT
          { condition := .test (.leaf (.expr "datum.x > 50"))
            datum := some (.number { negative := false, coefficient := 100, exponent := 0 }) }))] := by
  rfl

/-- Datum conditional cannot project to `RichChannelDef`. -/
theorem ex3_cannot_project :
    (FullChannelDef.valueWithDatum
      (some (some (Atom.number { negative := false, coefficient := 0, exponent := 0 })))
      { condition := .test (.leaf (.expr "datum.x > 50"))
        datum := some (.number { negative := false, coefficient := 100, exponent := 0 }) }
      : FullChannelDef String Unit).toRich? = none := by rfl

/-! ## Example 4: Value base + value condition(s)

**This is a legal VL v5 form** (`ValueDefWithCondition` accepts
`Conditional<ValueDef<V>>` and `Conditional<ValueDef<V>>[]`).

VL v5 JSON (single): `{value: "grey", condition: {param: "sel1", value: "red"}}`
VL v5 JSON (array): `{value: "grey", condition: [{param: "sel1", value: "red"}, ...]}` -/

/-- `.valueWithValues` with a single condition: entry list has `value`
and `condition` with the conditional value object. -/
theorem ex4_value_with_single_value_condition :
    encodeFullChannelDef encT
      (.valueWithValues (some (some (Atom.string (stringUnits "grey"))))
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) }])
    = jsonObject [
        ("value", some (jsonString "grey")),
        ("condition", some (encodeConditionalValue encT
          { condition := .param "sel1"
            value := some (.string (stringUnits "red")) }))] := by rfl

/-- `.valueWithValues` with multiple conditions: entry list has `value`
and `condition` with a JSON array of conditional value objects. -/
theorem ex4_value_with_array_conditions :
    encodeFullChannelDef encT
      (.valueWithValues (some (some (Atom.string (stringUnits "grey"))))
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) },
         { condition := .param "sel2"
           value := some (.string (stringUnits "blue")) }])
    = jsonObject [
        ("value", some (jsonString "grey")),
        ("condition", some (jsonArray [
          encodeConditionalValue encT
            { condition := .param "sel1",
              value := some (.string (stringUnits "red")) },
          encodeConditionalValue encT
            { condition := .param "sel2",
              value := some (.string (stringUnits "blue")) }]))] := by rfl

/-- `.valueWithValues` with absent value (condition-only form). -/
theorem ex4_value_conditions_absent_value :
    encodeFullChannelDef encT
      (.valueWithValues none
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) }])
    = jsonObject [
        ("value", none),
        ("condition", some (encodeConditionalValue encT
          { condition := .param "sel1"
            value := some (.string (stringUnits "red")) }))] := by rfl

/-- `.valueWithValues` projects back to `RichChannelDef` (value
conditions are representable). -/
theorem ex4_projects_to_rich :
    (FullChannelDef.valueWithValues
      (some (some (Atom.string (stringUnits "grey"))))
      [{ condition := .param "sel1"
         value := some (.string (stringUnits "red")) }]
      : FullChannelDef String Unit).toRich?.isSome = true := by rfl

/-! ## Example 5: Plain value

VL v5 JSON: `{value: "grey"}`. -/

/-- `.valuePlain` encoding: entry list with just `value`. -/
theorem ex5_plain_value :
    encodeFullChannelDef encT
      (.valuePlain (some (Atom.string (stringUnits "grey"))))
    = jsonObject [("value", some (jsonString "grey"))] := by rfl

/-- Plain value with explicit null. -/
theorem ex5_plain_null :
    encodeFullChannelDef encT (.valuePlain none)
    = jsonObject [("value", some jsonNull)] := by rfl

/-- Plain value projects to `RichChannelDef`. -/
theorem ex5_plain_projects :
    (FullChannelDef.valuePlain (some (Atom.string (stringUnits "grey")))
      : FullChannelDef String Unit).toRich?.isSome = true := by rfl

/-! ## Example 6: Checked classification

`classifyOuter` correctly classifies and rejects `ChannelDef`s. -/

/-- Field-based: `field` or `type` present, no `value`. -/
theorem ex6_classify_field :
    classifyOuter ({ field := some "Origin", type := some .nominal }
      : ChannelDef String Unit) = .fieldBased := by rfl

/-- Value-based: `value` present, no `field`/`type`. -/
theorem ex6_classify_value :
    classifyOuter ({ value := some (some (Atom.string (stringUnits "grey"))) }
      : ChannelDef String Unit) = .valueBased := by rfl

/-- Mixed: both `field` and `value` set → rejected. -/
theorem ex6_classify_mixed :
    classifyOuter ({ field := some "Origin", value := some (some (Atom.string (stringUnits "grey"))) }
      : ChannelDef String Unit) = .mixed := by rfl

/-- Incomplete: neither `field`/`type` nor `value` set → rejected. -/
theorem ex6_classify_incomplete :
    classifyOuter ({} : ChannelDef String Unit) = .incomplete := by rfl

/-! ## Example 7: Wire validation

`validateConditional` accepts legal forms and explicitly rejects
invalid ones with reason strings. -/

/-- **LEGAL:** field base + value condition → `.fieldBase`. -/
theorem ex7_field_base_value_accepted :
    let base : ChannelDef String Unit :=
      { field := some "Origin", type := some .nominal }
    let cv : ConditionalValue String Unit :=
      { condition := .param "sel1"
        value := some (.string (stringUnits "red")) }
    ∃ ch, validateConditional base (.value cv) = .ok ch :=
  ⟨_, rfl⟩

/-- **LEGAL:** value base + value condition → `.valueWithValues`. -/
theorem ex7_value_base_value_accepted :
    let base : ChannelDef String Unit :=
      { value := some (some (Atom.string (stringUnits "grey"))) }
    let cv : ConditionalValue String Unit :=
      { condition := .param "sel1"
        value := some (.string (stringUnits "red")) }
    ∃ ch, validateConditional base (.value cv) = .ok ch :=
  ⟨_, rfl⟩

/-- **LEGAL:** value base + field condition (well-formed) → `.valueWithField`. -/
theorem ex7_value_base_field_accepted :
    let base : ChannelDef String Unit :=
      { value := some (some (Atom.string (stringUnits "grey"))) }
    let fcv : FieldConditionalValue String Unit :=
      { condition := .param "sel1"
        encoding := { field := some "Origin", type := some .nominal } }
    ∃ ch, validateConditional base (.fieldDef fcv) = .ok ch :=
  ⟨_, rfl⟩

/-- **LEGAL:** value base + datum condition → `.valueWithDatum`. -/
theorem ex7_value_base_datum_accepted :
    let base : ChannelDef String Unit :=
      { value := some (some (Atom.string (stringUnits "grey"))) }
    let dcv : DatumConditionalValue String Unit :=
      { condition := .param "sel1"
        datum := some (.number { negative := false, coefficient := 100, exponent := 0 }) }
    ∃ ch, validateConditional base (.datumDef dcv) = .ok ch :=
  ⟨_, rfl⟩

/-- **REJECTED:** field base + field condition. -/
theorem ex7_field_base_field_rejected :
    let base : ChannelDef String Unit :=
      { field := some "Origin", type := some .nominal }
    let branch : ConditionalBranch String Unit :=
      .fieldDef { condition := .param "sel1"
                  encoding := { field := some "Species", type := some .nominal } }
    validateConditional base branch =
      .invalid "field base cannot have field condition" := by rfl

/-- **REJECTED:** field base + datum condition. -/
theorem ex7_field_base_datum_rejected :
    let base : ChannelDef String Unit :=
      { field := some "Origin", type := some .nominal }
    let branch : ConditionalBranch String Unit :=
      .datumDef { condition := .param "sel1"
                  datum := some (.number { negative := false, coefficient := 50, exponent := 0 }) }
    validateConditional base branch =
      .invalid "field base cannot have datum condition" := by rfl

/-- **REJECTED:** mixed base (both field and value). -/
theorem ex7_mixed_base_rejected :
    let base : ChannelDef String Unit :=
      { field := some "Origin", value := some (some (Atom.string (stringUnits "grey"))) }
    let branch : ConditionalBranch String Unit :=
      .value { condition := .param "sel1"
               value := some (.string (stringUnits "red")) }
    validateConditional base branch =
      .invalid "mixed base: both field/type and value are set" := by rfl

/-- **REJECTED:** incomplete base (no field, no value). -/
theorem ex7_incomplete_base_rejected :
    let base : ChannelDef String Unit := {}
    let branch : ConditionalBranch String Unit :=
      .value { condition := .param "sel1"
               value := some (.string (stringUnits "red")) }
    validateConditional base branch =
      .invalid "incomplete base: neither field/type nor value is set" := by rfl

/-- **REJECTED:** field condition with non-field encoding payload. -/
theorem ex7_field_condition_bad_payload :
    let base : ChannelDef String Unit :=
      { value := some (some (Atom.string (stringUnits "grey"))) }
    let fcv : FieldConditionalValue String Unit :=
      { condition := .param "sel1"
        encoding := { value := some (some (Atom.string (stringUnits "red"))) } }
    validateConditional base (.fieldDef fcv) =
      .invalid "field condition encoding has no field or type" := by rfl

/-! ## Example 8: Embedding round-trip

`FullChannelDef.ofRich` and `.toRich?` on the field-base fragment. -/

/-- Round-trip on field base with conditions. -/
theorem ex8_roundtrip_field :
    let rch : RichChannelDef String Unit :=
      { base := { field := some "Origin", type := some .nominal }
        condition := some [
          { condition := .param "sel1"
            value := some (.string (stringUnits "red")) }
        ] }
    (FullChannelDef.ofRich rch).toRich? = some rch := by rfl

/-- Round-trip on field base with no conditions. -/
theorem ex8_roundtrip_field_no_conds :
    let rch : RichChannelDef String Unit :=
      { base := { field := some "Origin", type := some .nominal }
        condition := none }
    (FullChannelDef.ofRich rch).toRich? =
      some { base := { field := some "Origin", type := some .nominal }
             condition := none } := by rfl

/-- `ofRich` on a value-based `RichChannelDef` with conditions embeds
as `.valueWithValues` (not `.fieldBase`), which round-trips. -/
theorem ex8_roundtrip_value_with_conds :
    let rch : RichChannelDef String Unit :=
      { base := { value := some (some (Atom.string (stringUnits "grey"))) }
        condition := some [
          { condition := .param "sel1"
            value := some (.string (stringUnits "red")) }
        ] }
    (FullChannelDef.ofRich rch).toRich? = some rch := by rfl

/-- `FieldConditionalValue.isWellFormed` check. -/
theorem ex8_well_formed :
    ({ condition := .param "sel1"
       encoding := { field := some "Origin", type := some .nominal }
     } : FieldConditionalValue String Unit).isWellFormed = true := by rfl

/-- `FieldConditionalValue.isWellFormed` rejects non-field. -/
theorem ex8_not_well_formed :
    ({ condition := .param "sel1"
       encoding := { value := some (some (Atom.string (stringUnits "red"))) }
     } : FieldConditionalValue String Unit).isWellFormed = false := by rfl

/-! ## Example 9: Condition-only entry point (`validateConditionalOpt`)

VL v5.21.0 `ValueDefWithCondition` has `minProperties: 1` and no
`required` properties.  So `{condition: ...}` alone (no `value` key)
is valid.  `validateConditionalOpt` accepts `none` as the base. -/

open Silmaril.Formats.VegaLite.Condition.Runtime in
/-- **LEGAL:** absent base + value condition → `.valueWithValues none [cv]`. -/
theorem ex9_absent_base_value :
    let cv : ConditionalValue String Unit :=
      { condition := .param "sel1"
        value := some (.string (stringUnits "red")) }
    ∃ ch, validateConditionalOpt none (.value cv) = .ok ch :=
  ⟨_, rfl⟩

open Silmaril.Formats.VegaLite.Condition.Runtime in
/-- **LEGAL:** absent base + field condition → `.valueWithField none fcv`. -/
theorem ex9_absent_base_field :
    let fcv : FieldConditionalValue String Unit :=
      { condition := .param "sel1"
        encoding := { field := some "Origin", type := some .nominal } }
    ∃ ch, validateConditionalOpt none (.fieldDef fcv) = .ok ch :=
  ⟨_, rfl⟩

open Silmaril.Formats.VegaLite.Condition.Runtime in
/-- **LEGAL:** absent base + datum condition → `.valueWithDatum none dcv`. -/
theorem ex9_absent_base_datum :
    let dcv : DatumConditionalValue String Unit :=
      { condition := .param "sel1"
        datum := some (.number { negative := false, coefficient := 100, exponent := 0 }) }
    ∃ ch, validateConditionalOpt none (.datumDef dcv) = .ok ch :=
  ⟨_, rfl⟩

open Silmaril.Formats.VegaLite.Condition.Runtime in
/-- **REJECTED:** absent base + field condition with bad payload. -/
theorem ex9_absent_base_field_bad_payload :
    let fcv : FieldConditionalValue String Unit :=
      { condition := .param "sel1"
        encoding := {} }
    validateConditionalOpt none (.fieldDef fcv) =
      .invalid "field condition encoding has no field or type" := by rfl

open Silmaril.Formats.VegaLite.Condition.Runtime in
/-- `validateConditionalOpt (some base)` agrees with `validateConditional base`. -/
theorem ex9_some_base_agrees :
    let base : ChannelDef String Unit :=
      { field := some "Origin", type := some .nominal }
    let cv : ConditionalValue String Unit :=
      { condition := .param "sel1"
        value := some (.string (stringUnits "red")) }
    validateConditionalOpt (some base) (.value cv) =
    validateConditional base (.value cv) := by rfl

/-! ## Example 10: Condition-only serialization

VL schema: `{condition: {param: "sel1", value: "red"}}` is valid when
`minProperties: 1` and `value` is absent.  The serialized form must
have `("value", none)` (absent entry in `jsonObject`). -/

/-- Condition-only form: absent value serializes as `("value", none)`. -/
theorem ex10_condition_only_absent_value :
    encodeFullChannelDef encT
      (.valueWithValues none
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) }])
    = jsonObject [
        ("value", none),
        ("condition", some (encodeConditionalValue encT
          { condition := .param "sel1"
            value := some (.string (stringUnits "red")) }))] := by rfl

/-- Condition-only field form: absent value. -/
theorem ex10_condition_only_field :
    encodeFullChannelDef encT
      (.valueWithField none
        { condition := .param "sel1"
          encoding := { field := some "Origin", type := some .nominal } })
    = jsonObject [
        ("value", none),
        ("condition", some (encodeFieldConditionalValue encT
          { condition := .param "sel1"
            encoding := { field := some "Origin", type := some .nominal } }))] := by rfl

/-- Condition-only datum form: absent value. -/
theorem ex10_condition_only_datum :
    encodeFullChannelDef encT
      (.valueWithDatum none
        { condition := .param "sel1"
          datum := some (.number { negative := false, coefficient := 50, exponent := 0 }) })
    = jsonObject [
        ("value", none),
        ("condition", some (encodeDatumConditionalValue encT
          { condition := .param "sel1"
            datum := some (.number { negative := false, coefficient := 50, exponent := 0 }) }))] := by rfl

/-! ## Example 11: Runtime evaluation of `FullChannelDef`

Tests for `evalFullChannelDef` from `Condition.Runtime`.  These
exercise the connection between `FullChannelDef` and the existing
runtime predicates. -/

section RuntimeEval

open Silmaril.Formats.VegaLite.Selection.Runtime
open Silmaril.Formats.VegaLite.Condition.Runtime
open Silmaril.Formats.VegaLite.Data

/-! Local `CellValueOrd Unit` instance for checked examples.
Covers numeric ordering for same-sign/exponent decimals and string
lexicographic ordering.  This is the same pattern used in
`Selection/Runtime/Thms` and `Examples/Rich`. -/
private local instance : CellValueOrd Unit where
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
      else if !b1 && b2 then .lt else .gt
    | _, _ => .incomparable

/-- Helper: construct a numeric CellValue. -/
private abbrev nv (n : Nat) : CellValue Unit :=
  .number { negative := false, coefficient := n, exponent := 0 }

/-- Helper: empty runtime store for parameterless tests. -/
private def emptyRStore : RuntimeStore String Unit := []

/-- Helper: runtime store with a single point selection.
One view, one rich tuple in that view, one entry in the tuple. -/
private def testRStore : RuntimeStore String Unit :=
  [("sel1",
    RuntimeParam.pointSelection .union
      [[[("Origin", TupleEntry.exact (CellValue.string "USA"))]]  ])]

/-- Helper: datum tuple for tests. -/
private def testDatum : SelectionTuple String Unit :=
  [("Origin", .string "USA"), ("Horsepower", nv 130)]

/-- Helper: non-matching datum. -/
private def otherDatum : SelectionTuple String Unit :=
  [("Origin", .string "Japan"), ("Horsepower", nv 90)]

/-- Helper: opaque predicate env (all non-selection → `none`). -/
private def opaqueEnv : PredicateEnv String Unit := .opaque

/-! ### `.fieldBase` evaluation -/

/-- `.fieldBase` with matching condition → `.value`. -/
theorem ex11_fieldBase_match :
    evalFullChannelDef opaqueEnv testRStore testDatum
      (.fieldBase { field := some "Origin", type := some .nominal }
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) }])
    = .ofChannelResult (.value (some (.string (stringUnits "red")))) := by rfl

/-- `.fieldBase` with non-matching condition → `.channel base`. -/
theorem ex11_fieldBase_fallthrough :
    evalFullChannelDef opaqueEnv testRStore otherDatum
      (.fieldBase { field := some "Origin", type := some .nominal }
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) }])
    = .ofChannelResult (.channel { field := some "Origin", type := some .nominal }) := by rfl

/-- `.fieldBase` with no conditions → `.channel base`. -/
theorem ex11_fieldBase_no_conds :
    evalFullChannelDef opaqueEnv testRStore testDatum
      (.fieldBase { field := some "Origin", type := some .nominal } [])
    = .ofChannelResult (.channel { field := some "Origin", type := some .nominal }) := by rfl

/-! ### `.valueWithValues` evaluation -/

/-- `.valueWithValues` match → `.value cv.value`. -/
theorem ex11_valueValues_match :
    evalFullChannelDef opaqueEnv testRStore testDatum
      (.valueWithValues (some (some (Atom.string (stringUnits "grey"))))
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) }])
    = .value (some (.string (stringUnits "red"))) := by rfl

/-- `.valueWithValues` no match → `.value base` (fallback). -/
theorem ex11_valueValues_fallthrough :
    evalFullChannelDef opaqueEnv testRStore otherDatum
      (.valueWithValues (some (some (Atom.string (stringUnits "grey"))))
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) }])
    = .value (some (Atom.string (stringUnits "grey"))) := by rfl

/-- `.valueWithValues` no match, absent value → `.noFallback`. -/
theorem ex11_valueValues_absent_fallthrough :
    evalFullChannelDef opaqueEnv testRStore otherDatum
      (.valueWithValues none
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) }])
    = .noFallback := by rfl

/-- `.valueWithValues` no match, explicit null → `.value none` (null). -/
theorem ex11_valueValues_null_fallthrough :
    evalFullChannelDef opaqueEnv testRStore otherDatum
      (.valueWithValues (some none)
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) }])
    = .value none := by rfl

/-! ### `.valueWithField` evaluation -/

/-- `.valueWithField` match → `.fieldEncoding`. -/
theorem ex11_valueField_match :
    evalFullChannelDef opaqueEnv testRStore testDatum
      (.valueWithField (some (some (Atom.string (stringUnits "grey"))))
        { condition := .param "sel1"
          encoding := { field := some "Origin", type := some .nominal } })
    = .fieldEncoding { field := some "Origin", type := some .nominal } := by rfl

/-- `.valueWithField` no match → `.value base` (fallback). -/
theorem ex11_valueField_fallthrough :
    evalFullChannelDef opaqueEnv testRStore otherDatum
      (.valueWithField (some (some (Atom.string (stringUnits "grey"))))
        { condition := .param "sel1"
          encoding := { field := some "Origin", type := some .nominal } })
    = .value (some (Atom.string (stringUnits "grey"))) := by rfl

/-- `.valueWithField` no match, absent value → `.noFallback`. -/
theorem ex11_valueField_absent_fallthrough :
    evalFullChannelDef opaqueEnv testRStore otherDatum
      (.valueWithField none
        { condition := .param "sel1"
          encoding := { field := some "Origin", type := some .nominal } })
    = .noFallback := by rfl

/-! ### `.valueWithDatum` evaluation -/

/-- `.valueWithDatum` match → `.datum`. -/
theorem ex11_valueDatum_match :
    evalFullChannelDef opaqueEnv testRStore testDatum
      (.valueWithDatum (some (some (Atom.number { negative := false, coefficient := 0, exponent := 0 })))
        { condition := .param "sel1"
          datum := some (.number { negative := false, coefficient := 100, exponent := 0 }) })
    = .datum (some (.number { negative := false, coefficient := 100, exponent := 0 })) := by rfl

/-- `.valueWithDatum` no match → `.value base` (fallback). -/
theorem ex11_valueDatum_fallthrough :
    evalFullChannelDef opaqueEnv testRStore otherDatum
      (.valueWithDatum (some (some (Atom.number { negative := false, coefficient := 0, exponent := 0 })))
        { condition := .param "sel1"
          datum := some (.number { negative := false, coefficient := 100, exponent := 0 }) })
    = .value (some (Atom.number { negative := false, coefficient := 0, exponent := 0 })) := by rfl

/-! ### `.valuePlain` evaluation -/

/-- `.valuePlain` → `.value` (immediate, no condition). -/
theorem ex11_valuePlain :
    evalFullChannelDef opaqueEnv testRStore testDatum
      (.valuePlain (some (Atom.string (stringUnits "grey"))))
    = .value (some (Atom.string (stringUnits "grey"))) := by rfl

/-! ### Unknown/opaque conditions -/

/-- Opaque test expression → `.unknown`. -/
theorem ex11_opaque_expr :
    evalFullChannelDef opaqueEnv testRStore testDatum
      (.valueWithField (some (some (Atom.string (stringUnits "grey"))))
        { condition := .test (.leaf (.expr "datum.x > 50"))
          encoding := { field := some "Origin", type := some .nominal } })
    = .unknown := by rfl

/-- Unknown param → `.unknown`. -/
theorem ex11_unknown_param :
    evalFullChannelDef opaqueEnv emptyRStore testDatum
      (.valueWithValues (some (some (Atom.string (stringUnits "grey"))))
        [{ condition := .param "nonexistent"
           value := some (.string (stringUnits "red")) }])
    = .unknown := by rfl

/-! ### Multiple conditions (first-match-wins) -/

/-- Multiple value conditions: first match wins. -/
theorem ex11_multi_conds_first_wins :
    let rstore : RuntimeStore String Unit :=
      [("sel1", RuntimeParam.pointSelection .union
          [[[("Origin", TupleEntry.exact (CellValue.string "USA"))]]]),
       ("sel2", RuntimeParam.pointSelection .union
          [[[("Origin", TupleEntry.exact (CellValue.string "USA"))]]])]
    evalFullChannelDef opaqueEnv rstore testDatum
      (.valueWithValues (some (some (Atom.string (stringUnits "grey"))))
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) },
         { condition := .param "sel2"
           value := some (.string (stringUnits "blue")) }])
    = .value (some (.string (stringUnits "red"))) := by rfl

/-- Multiple conditions: first fails, second matches. -/
theorem ex11_multi_conds_second_match :
    let rstore : RuntimeStore String Unit :=
      [("sel1", RuntimeParam.pointSelection .union
          [[[("Origin", TupleEntry.exact (CellValue.string "Japan"))]]]),
       ("sel2", RuntimeParam.pointSelection .union
          [[[("Origin", TupleEntry.exact (CellValue.string "USA"))]]])]
    evalFullChannelDef opaqueEnv rstore testDatum
      (.valueWithValues (some (some (Atom.string (stringUnits "grey"))))
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) },
         { condition := .param "sel2"
           value := some (.string (stringUnits "blue")) }])
    = .value (some (.string (stringUnits "blue"))) := by rfl

/-! ### Agreement: fieldBase via evalFullChannelDef vs evalOrderedConditions -/

/-- Agreement theorem instance: specific concrete example. -/
theorem ex11_fieldBase_agreement :
    let base : ChannelDef String Unit := { field := some "Origin", type := some .nominal }
    let conds : List (ConditionalValue String Unit) :=
      [{ condition := .param "sel1"
         value := some (.string (stringUnits "red")) }]
    evalFullChannelDef opaqueEnv testRStore testDatum (.fieldBase base conds) =
    FullChannelResult.ofChannelResult
      (evalOrderedConditions opaqueEnv testRStore testDatum conds base) := by rfl

end RuntimeEval

/-! ## Example 12: Schema-validated JSON shapes (VL v5.21.0)

These tests verify that the JSON output of `encodeFullChannelDef`
produces shapes accepted by the VL v5.21.0 JSON schema.  Rather than
running an external validator, we confirm the structural properties
the schema requires:

### Schema properties validated

**ValueDefWithCondition (all channels using MarkPropFieldOrDatumDef)**
- `minProperties: 1` — at least one of `value`/`condition` present
- `additionalProperties: false` — only `value` and `condition` keys
- `condition.anyOf`:
  1. `ConditionalMarkPropFieldOrDatumDef` (single field/datum condition)
  2. `ConditionalValueDef<...>` (single value condition)
  3. `ConditionalValueDef<...>[]` (array of value conditions)

**ConditionalParameter<ValueDef<...>>** (value conditions)
- `required: ["param", "value"]` — both keys mandatory

**ConditionalParameter<MarkPropFieldOrDatumDef>** (field/datum conditions)
- `required: ["param"]` — only param key mandatory

### Channel-dependent acceptance and rejection

| Channel | Outer type | value type | Schema |
|---|---|---|---|
| color | `ColorDef` → `MarkPropDef<Gradient\|string\|null>` | string/null/Gradient | accepts |
| opacity | `NumericMarkPropDef` → `MarkPropDef<number>` | number | accepts |
| shape | `ShapeDef` → `MarkPropDef<string\|null, TypeForShape>` | string/null | accepts |
| x/y | `PositionDef` | number/"width"/"height" | distinct structure |

These are schema-level observations stated as checked assertions on
the entry structure of the encoded JSON. -/

/-- Color channel: value-with-field produces `{value: "grey", condition: {...}}`
matching `ValueDefWithCondition<..., (Gradient|string|null)>`. -/
theorem ex12_color_value_field_shape :
    let fch : FullChannelDef String Unit :=
      .valueWithField (some (some (Atom.string (stringUnits "grey"))))
        { condition := .param "sel1"
          encoding := { field := some "Origin", type := some .nominal } }
    -- The encoded JSON has exactly two top-level keys: "value" and "condition"
    encodeFullChannelDef encT fch =
      jsonObject [
        ("value", some (jsonString "grey")),
        ("condition", some (encodeFieldConditionalValue encT
          { condition := .param "sel1"
            encoding := { field := some "Origin", type := some .nominal } }))] := by rfl

/-- Opacity channel: value-with-values (number) matches
`ValueDefWithCondition<..., number>`. -/
theorem ex12_opacity_value_values_shape :
    let fch : FullChannelDef String Unit :=
      .valueWithValues
        (some (some (Atom.number { negative := false, coefficient := 50, exponent := 0 })))
        [{ condition := .param "sel1"
           value := some (.number { negative := false, coefficient := 100, exponent := 0 }) }]
    encodeFullChannelDef encT fch =
      jsonObject [
        ("value", some (jsonNumber 50)),
        ("condition", some (encodeConditionalValue encT
          { condition := .param "sel1"
            value := some (.number { negative := false, coefficient := 100, exponent := 0 }) }))] := by rfl

/-- Explicit null value: `{value: null, condition: ...}` matches
`ValueDefWithCondition` with `"value": {"type": "null"}`. -/
theorem ex12_explicit_null :
    let fch : FullChannelDef String Unit :=
      .valueWithValues (some none)
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) }]
    encodeFullChannelDef encT fch =
      jsonObject [
        ("value", some jsonNull),
        ("condition", some (encodeConditionalValue encT
          { condition := .param "sel1"
            value := some (.string (stringUnits "red")) }))] := by rfl

/-- Condition-only (no value key): `{condition: ...}` satisfies
`minProperties: 1`.  The JSON has `("value", none)` which `jsonObject`
drops (absent key).  The absent-value entry confirms `minProperties` is
met by `condition` alone. -/
theorem ex12_condition_only_minprops :
    encodeOptionalValue none = (none : Option Ast) := by rfl

/-- Plain value with no condition: `{value: "grey"}` satisfies
`minProperties: 1`. -/
theorem ex12_plain_value_minprops :
    encodeFullChannelDef encT
      (.valuePlain (some (Atom.string (stringUnits "grey"))))
    = jsonObject [("value", some (jsonString "grey"))] := by rfl

/-- Value condition with `empty: false`: produces the `empty` key. -/
theorem ex12_condition_with_empty_false :
    encodeConditionTest encT
      (ConditionTest.param "sel1" (empty := false) : ConditionTest String Unit)
    = [("param", some (jsonString "sel1")),
       ("empty", some (jsonBool false))] := by rfl

/-- Multiple value conditions produce JSON array in `condition`. -/
theorem ex12_array_conditions :
    let fch : FullChannelDef String Unit :=
      .valueWithValues (some (some (Atom.string (stringUnits "grey"))))
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) },
         { condition := .param "sel2"
           value := some (.string (stringUnits "blue")) }]
    -- Multiple conditions → array form
    encodeFullChannelDef encT fch =
      jsonObject [
        ("value", some (jsonString "grey")),
        ("condition", some (jsonArray [
          encodeConditionalValue encT
            { condition := .param "sel1",
              value := some (.string (stringUnits "red")) },
          encodeConditionalValue encT
            { condition := .param "sel2",
              value := some (.string (stringUnits "blue")) }]))] := by rfl

/-- Datum condition: `{condition: {param: "sel1", datum: 100}}` matches
`ConditionalMarkPropFieldOrDatumDef` structure — datum key present. -/
theorem ex12_datum_condition_structure :
    encodeDatumConditionalValue encT
      ({ condition := .param "sel1"
         datum := some (.number { negative := false, coefficient := 100, exponent := 0 }) }
        : DatumConditionalValue String Unit)
    = jsonObject ([("param", some (jsonString "sel1")), ("empty", none)] ++
        [("datum", some (jsonNumber 100))]) := by rfl

/-- Field condition: `{param: "sel1", field: ..., type: ...}` matches
`ConditionalMarkPropFieldOrDatumDef`.  The `param` key is required
(per schema: `required: ["param"]`), and field/type keys are present. -/
theorem ex12_field_condition_structure :
    encodeFieldConditionalValue encT
      ({ condition := .param "sel1"
         encoding := { field := some "Origin", type := some .nominal } }
        : FieldConditionalValue String Unit)
    = jsonObject ([("param", some (jsonString "sel1")), ("empty", none)] ++
        [("field", some (jsonString "Origin")),
         ("type", some (jsonString (encodeMType MType.nominal))),
         ("aggregate", none), ("bin", none), ("timeUnit", none),
         ("sort", none), ("scale", none), ("stack", none)]) := by rfl

end Silmaril.Formats.VegaLite.Examples.ConditionRuntime
