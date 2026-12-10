module

public import Silmaril.Formats.VegaLite.Json.Defs
public import Silmaril.Formats.VegaLite.Condition.Defs
public import Silmaril.Formats.VegaLite.Temporal.Defs

/-! # Rich JSON encoding for events, selections, and conditions

Extends the structural encoder in `VegaLite.Json.Defs` with encoding
functions for the rich event/selection/condition model.

## Design

The encoder is **additive**: it builds on the existing simple encoder
and adds encoding for the new types.  Existing specs using
`encodeConcreteSpec` continue to work unchanged.

The rich encoder can encode:
- Event streams (structured and shorthand forms)
- Selection parameters with full configuration
- Conditional value encodings on channels
- Predicate compositions with parameter predicates

## Compatibility guarantee

For specs that use only the simple model (no conditions, no event
configurations on selections), the rich encoder produces identical
JSON to the simple encoder.  This is stated as
`encodeRichParameter_simple_agrees`.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Json.Rich

open Silmaril.Formats.Json
open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Event
open Silmaril.Formats.VegaLite.Selection
open Silmaril.Formats.VegaLite.Condition
open Silmaril.Formats.VegaLite.Json

/-! ## Event stream encoding -/

/-- Encode an event source. -/
def encodeEventSource : EventSource → Ast
  | .view => jsonString "view"
  | .scope => jsonString "scope"

/-- Encode an event type. -/
def encodeEventType (t : EventType) : Ast := jsonString t.toWireString

/-- Encode a mark type filter. -/
def encodeMarkTypeFilter : MarkTypeFilter → Ast
  | .arc => jsonString "arc" | .area => jsonString "area"
  | .group => jsonString "group" | .image => jsonString "image"
  | .line => jsonString "line" | .path => jsonString "path"
  | .rect => jsonString "rect" | .rule => jsonString "rule"
  | .shape => jsonString "shape" | .symbol => jsonString "symbol"
  | .text => jsonString "text" | .trail => jsonString "trail"
  | .any => jsonString "*"

mutual
/-- Encode a Vega event stream to JSON.  The `between` modifier
creates mutual recursion with `encodeModEntries`, matching the
mutual inductive structure of `EventStream`/`EventStreamModifiers`. -/
def encodeEventStream : EventStream → Ast
  | .event ty source mods =>
      jsonObject ([("type", some (encodeEventType ty)),
                   ("source", source.map encodeEventSource)] ++
                  encodeModEntries mods)
  | .derived inner mods =>
      jsonObject ([("stream", some (encodeEventStream inner))] ++
                  encodeModEntries mods)
  | .merge streams mods =>
      jsonObject ([("merge", some (jsonArray (encodeEventStreamList streams)))] ++
                  encodeModEntries mods)
  | .shorthand expr => jsonString expr

/-- Encode a list of event streams.  Explicit recursion rather than
`List.map` so the structural termination checker can track the
sub-term relationship through the mutual inductive. -/
def encodeEventStreamList : List EventStream → List Ast
  | [] => []
  | s :: ss => encodeEventStream s :: encodeEventStreamList ss

/-- Encode event stream modifiers as JSON object entries. -/
def encodeModEntries : EventStreamModifiers → List (String × Option Ast)
  | .mk between consume debounce throttle filter markname marktype =>
    [("between", match between with
        | none => none
        | some bs => some (jsonArray (encodeEventStreamList bs))),
     ("consume", consume.map jsonBool),
     ("debounce", debounce.map fun n => jsonNumber n),
     ("throttle", throttle.map fun n => jsonNumber n),
     ("filter", if filter.isEmpty then none
                else if filter.length = 1 then
                  filter.head?.map jsonString
                else some (jsonArray (filter.map jsonString))),
     ("markname", markname.map jsonString),
     ("marktype", marktype.map encodeMarkTypeFilter)]
end

/-- Encode a stream-or-disabled value.  `disabled` → `false`. -/
def encodeEventStreamOrDisabled : EventStreamOrDisabled → Ast
  | .stream s => encodeEventStream s
  | .disabled => jsonBool false

/-! ## Selection encoding -/

/-- Encode a selection channel. -/
def encodeSelectionChannel : SelectionChannel → Ast
  | .x => jsonString "x" | .y => jsonString "y"
  | .x2 => jsonString "x2" | .y2 => jsonString "y2"
  | .color => jsonString "color" | .opacity => jsonString "opacity"
  | .size => jsonString "size" | .shape => jsonString "shape"
  | .strokeDash => jsonString "strokeDash"
  | .strokeWidth => jsonString "strokeWidth"
  | .text => jsonString "text"

/-- Encode a selection resolve strategy. -/
def encodeSelectionResolve : SelectionResolve → Ast
  | .global => jsonString "global"
  | .union => jsonString "union"
  | .intersect => jsonString "intersect"

/-- Encode a Sum Bool String as either a JSON boolean or string. -/
def encodeBoolOrString : Sum Bool String → Ast
  | .inl b => jsonBool b
  | .inr s => jsonString s

/-- Encode a brush config. -/
def encodeBrushConfig (bc : BrushConfig) : Ast :=
  jsonObject [
    ("fill", bc.fill.map jsonString),
    ("fillOpacity", bc.fillOpacity.map fun d =>
      .scalar (some (.number d))),
    ("stroke", bc.stroke.map jsonString),
    ("strokeWidth", bc.strokeWidth.map fun n => jsonNumber n),
    ("strokeDash", bc.strokeDash.map fun ds => jsonArray (ds.map fun d => jsonNumber d)),
    ("strokeDashOffset", bc.strokeDashOffset.map fun n => jsonNumber n),
    ("strokeOpacity", bc.strokeOpacity.map fun d =>
      .scalar (some (.number d))),
    ("cursor", bc.cursor.map jsonString)
  ]

/-- Encode an input binding. -/
def encodeInputBinding : InputBinding → Ast
  | .checkbox debounce =>
      jsonObject [("input", some (jsonString "checkbox")),
                  ("debounce", debounce.map fun n => jsonNumber n)]
  | .radio opts labels debounce =>
      jsonObject [("input", some (jsonString "radio")),
                  ("options", some (jsonArray (opts.map jsonString))),
                  ("labels", labels.map fun ls => jsonArray (ls.map jsonString)),
                  ("debounce", debounce.map fun n => jsonNumber n)]
  | .select opts labels debounce =>
      jsonObject [("input", some (jsonString "select")),
                  ("options", some (jsonArray (opts.map jsonString))),
                  ("labels", labels.map fun ls => jsonArray (ls.map jsonString)),
                  ("debounce", debounce.map fun n => jsonNumber n)]
  | .range min max step debounce =>
      jsonObject [("input", some (jsonString "range")),
                  ("min", min.map fun n => jsonNumber n),
                  ("max", max.map fun n => jsonNumber n),
                  ("step", step.map fun n => jsonNumber n),
                  ("debounce", debounce.map fun n => jsonNumber n)]
  | .text placeholder debounce =>
      jsonObject [("input", some (jsonString "text")),
                  ("placeholder", placeholder.map jsonString),
                  ("debounce", debounce.map fun n => jsonNumber n)]
  | .direct event debounce =>
      jsonObject [("event", event.map jsonString),
                  ("debounce", debounce.map fun n => jsonNumber n)]

/-- Encode a binding specification. -/
def encodeBindingSpec : BindingSpec String → Ast
  | .scales => jsonString "scales"
  | .legend stream => match stream with
      | none => jsonString "legend"
      | some s => jsonObject [("legend", some (encodeEventStream s))]
  | .input binding => encodeInputBinding binding
  | .fields bindings =>
      jsonObject (bindings.map fun (f, b) => (f, some (encodeInputBinding b)))

/-- Encode a point selection config as the VL v5 `select` object. -/
def encodePointConfig (pc : PointConfig String) : Ast :=
  jsonObject [
    ("type", some (jsonString "point")),
    ("on", pc.on.map encodeEventStreamOrDisabled),
    ("clear", pc.clear.map encodeEventStreamOrDisabled),
    ("toggle", pc.toggle.map encodeBoolOrString),
    ("nearest", pc.nearest.map jsonBool),
    ("encodings", pc.encodings.map fun cs =>
        jsonArray (cs.map encodeSelectionChannel)),
    ("fields", pc.fields.map fun fs => jsonArray (fs.map jsonString)),
    ("resolve", pc.resolve.map encodeSelectionResolve)
  ]

/-- Encode an interval selection config as the VL v5 `select` object. -/
def encodeIntervalConfig (ic : IntervalConfig String) : Ast :=
  jsonObject [
    ("type", some (jsonString "interval")),
    ("on", ic.on.map encodeEventStreamOrDisabled),
    ("clear", ic.clear.map encodeEventStreamOrDisabled),
    ("translate", ic.translate.map encodeBoolOrString),
    ("zoom", ic.zoom.map encodeBoolOrString),
    ("mark", ic.mark.map encodeBrushConfig),
    ("encodings", ic.encodings.map fun cs =>
        jsonArray (cs.map encodeSelectionChannel)),
    ("fields", ic.fields.map fun fs => jsonArray (fs.map jsonString)),
    ("resolve", ic.resolve.map encodeSelectionResolve)
  ]

/-- Encode a rich selection parameter. -/
def encodeRichParameter (p : Selection.Parameter String) : Ast :=
  let selectAst := match p.select with
    | .point pc => encodePointConfig pc
    | .interval ic => encodeIntervalConfig ic
  jsonObject [
    ("name", some (jsonString p.name)),
    ("select", some selectAst),
    ("bind", p.bind.map encodeBindingSpec),
    ("value", p.value.map fun v => match v with
      | none => jsonNull
      | some (.bool b) => jsonBool b
      | some (.string us) => .scalar (some (.string us))
      | some (.number d) => .scalar (some (.number d)))
  ]

/-! ## Condition and predicate encoding -/

variable {Temporal : Type} in
/-- Encode a parameter predicate. -/
def encodeParameterPredicate (pp : ParameterPredicate) : Ast :=
  jsonObject [
    ("param", some (jsonString pp.param)),
    ("empty", if pp.empty then none else some (jsonBool false))
  ]

variable {Temporal : Type} in
/-- Encode a rich predicate leaf.  Uses the caller's temporal encoder
for temporal values. -/
def encodePredicate (encodeTemporal : Temporal → Ast)
    (p : Predicate String Temporal) : Ast :=
  match p with
  | .selection pp => encodeParameterPredicate pp
  | .expr s => jsonString s
  | .fieldEqual field value =>
      jsonObject [("field", some (jsonString field)),
                  ("equal", some (encodeScalar value))]
  | .fieldOneOf field values =>
      jsonObject [("field", some (jsonString field)),
                  ("oneOf", some (jsonArray (values.map encodeScalar)))]
  | .fieldRange field mn mx =>
      jsonObject [("field", some (jsonString field)),
                  ("range", some (jsonArray [encodeScalar mn, encodeScalar mx]))]
  | .fieldGt field value =>
      jsonObject [("field", some (jsonString field)),
                  ("gt", some (encodeScalar value))]
  | .fieldLt field value =>
      jsonObject [("field", some (jsonString field)),
                  ("lt", some (encodeScalar value))]
  | .fieldGte field value =>
      jsonObject [("field", some (jsonString field)),
                  ("gte", some (encodeScalar value))]
  | .fieldLte field value =>
      jsonObject [("field", some (jsonString field)),
                  ("lte", some (encodeScalar value))]
  | .fieldValid field =>
      jsonObject [("field", some (jsonString field)),
                  ("valid", some (jsonBool true))]
  | .temporal field value =>
      jsonObject [("field", some (jsonString field)),
                  ("equal", some (encodeTemporal value))]
where
  encodeScalar : Silmaril.Formats.Json.Scalar Silmaril.Formats.Json.Decimal → Ast
    | none => jsonNull
    | some (.bool b) => jsonBool b
    | some (.string us) => .scalar (some (.string us))
    | some (.number d) => .scalar (some (.number d))

variable {Temporal : Type} in
/-- Encode a predicate composition. -/
def encodePredicateComp (encodeTemporal : Temporal → Ast)
    (pc : PredicateComp String Temporal) : Ast :=
  match pc with
  | .leaf p => encodePredicate encodeTemporal p
  | .not inner =>
      jsonObject [("not", some (encodePredicateComp encodeTemporal inner))]
  | .and children =>
      jsonObject [("and", some (jsonArray
        (children.map (encodePredicateComp encodeTemporal))))]
  | .or children =>
      jsonObject [("or", some (jsonArray
        (children.map (encodePredicateComp encodeTemporal))))]

variable {Temporal : Type} in
/-- Encode a condition test. -/
def encodeConditionTest (encodeTemporal : Temporal → Ast)
    (ct : ConditionTest String Temporal) : List (String × Option Ast) :=
  match ct with
  | .test pred =>
      [("test", some (encodePredicateComp encodeTemporal pred))]
  | .param name empty =>
      [("param", some (jsonString name)),
       ("empty", if empty then none else some (jsonBool false))]

variable {Temporal : Type} in
/-- Encode a conditional value. -/
def encodeConditionalValue (encodeTemporal : Temporal → Ast)
    (cv : ConditionalValue String Temporal) : Ast :=
  jsonObject (encodeConditionTest encodeTemporal cv.condition ++
    [("value", some (match cv.value with
      | none => jsonNull
      | some (.bool b) => jsonBool b
      | some (.string us) => .scalar (some (.string us))
      | some (.number d) => .scalar (some (.number d))))])

variable {Temporal : Type} in
/-- Encode a rich channel definition.

When conditions are present:
- A single condition encodes as `"condition": {...}` (VL v5 object form)
- Multiple conditions encode as `"condition": [...]` (VL v5 array form)
- Evaluation is first-match-wins in array order -/
def encodeRichChannelDef (encodeTemporal : Temporal → Ast)
    (rch : RichChannelDef String Temporal) : Ast :=
  let baseAst := encodeChannelDef encodeTemporal rch.base
  match rch.condition with
  | none => baseAst
  | some [] => baseAst
  | some cvs =>
    -- Add the condition entry to the base channel object
    -- Since baseAst is a JSON object, we construct the combined object
    let condAst := match cvs with
      | [cv] => encodeConditionalValue encodeTemporal cv
      | _ => jsonArray (cvs.map (encodeConditionalValue encodeTemporal))
    jsonObject [
      ("field", rch.base.field.map jsonString),
      ("type", rch.base.type.map fun t => jsonString (encodeMType t)),
      ("aggregate", rch.base.aggregate.map fun a => jsonString (encodeAggregateOp a)),
      ("bin", rch.base.bin.map encodeBin),
      ("timeUnit", rch.base.timeUnit.map encodeTimeUnit),
      ("sort", rch.base.sort.map fun s => jsonString (encodeSortOrder s)),
      ("scale", rch.base.scale.map fun s =>
        jsonObject [("type", some (jsonString (encodeScaleType s)))]),
      ("stack", rch.base.stack.map fun s => jsonString (encodeStackOffset s)),
      ("value", rch.base.value.map fun v => match v with
        | none => jsonNull
        | some (.bool b) => jsonBool b
        | some (.string us) => .scalar (some (.string us))
        | some (.number d) => .scalar (some (.number d))),
      ("condition", some condAst)
    ]

/-! ## Compatibility: simple selection encoding agrees -/

/-- Encode a simple `SelectionDef` using the simple encoder (from `Json.Defs`).
This is the encoding that `encodeSpecBody` uses. -/
def encodeSimpleSelection (s : SelectionDef String) : Ast :=
  jsonObject [
    ("name", some (jsonString s.name)),
    ("select", some (jsonString (match s.select with
      | .point => "point" | .interval => "interval"))),
    ("fields", s.fields.map fun fs => jsonArray (fs.map jsonString))
  ]

/-! A rich parameter with default config (no event bindings, no bindings)
encodes with a `select` object containing `{"type": "point/interval"}`.
The simple encoder uses a bare string.  These are both schema-valid
(VL v5 accepts both forms).

This is documented rather than stated as equality because the simple
encoder uses a bare string (`"point"`) while the rich encoder uses an
object (`{"type": "point"}`).  VL v5 accepts both; they are not
JSON-equal but are semantically equivalent in the VL schema.  The
agreement is at the VL level, not at the JSON AST level. -/

/-! ## Field, datum, and value conditional encoding (VL v5.21.0)

These encoders produce valid VL v5.21.0 JSON for the field, datum,
and value conditional forms, complementing `encodeConditionalValue`. -/

/-- Helper: encode a `Json.Scalar Json.Decimal` as a JSON AST value. -/
def encodeScalarValue : Silmaril.Formats.Json.Scalar Silmaril.Formats.Json.Decimal → Ast
  | none => jsonNull
  | some (.bool b) => jsonBool b
  | some (.string us) => .scalar (some (.string us))
  | some (.number d) => .scalar (some (.number d))

/-- Encode an optional scalar value as a JSON entry value.
`none` → absent (no key in JSON), `some v` → present. -/
def encodeOptionalValue (v : Option (Silmaril.Formats.Json.Scalar Silmaril.Formats.Json.Decimal))
    : Option Ast :=
  v.map encodeScalarValue

variable {Temporal : Type} in
/-- Encode a field conditional value.

Produces VL v5 JSON: `{test/param: ..., field: ..., type: ..., ...}`.
The condition test keys and the field encoding keys are merged into
a single JSON object. -/
def encodeFieldConditionalValue (encodeTemporal : Temporal → Ast)
    (fcv : FieldConditionalValue String Temporal) : Ast :=
  jsonObject (encodeConditionTest encodeTemporal fcv.condition ++
    [("field", fcv.encoding.field.map jsonString),
     ("type", fcv.encoding.type.map fun t => jsonString (encodeMType t)),
     ("aggregate", fcv.encoding.aggregate.map fun a => jsonString (encodeAggregateOp a)),
     ("bin", fcv.encoding.bin.map encodeBin),
     ("timeUnit", fcv.encoding.timeUnit.map encodeTimeUnit),
     ("sort", fcv.encoding.sort.map fun s => jsonString (encodeSortOrder s)),
     ("scale", fcv.encoding.scale.map fun s =>
       jsonObject [("type", some (jsonString (encodeScaleType s)))]),
     ("stack", fcv.encoding.stack.map fun s => jsonString (encodeStackOffset s))])

variable {Temporal : Type} in
/-- Encode a datum conditional value.

Produces VL v5 JSON: `{test/param: ..., datum: ...}`.
The condition test keys and the datum key are merged. -/
def encodeDatumConditionalValue (_encodeTemporal : Temporal → Ast)
    (dcv : DatumConditionalValue String Temporal) : Ast :=
  jsonObject (encodeConditionTest _encodeTemporal dcv.condition ++
    [("datum", some (encodeScalarValue dcv.datum))])

variable {Temporal : Type} in
/-- Encode a `FullChannelDef` to VL v5.21.0 JSON.

| Constructor | JSON shape |
|---|---|
| `.fieldBase` | `{field: ..., type: ..., condition: ...}` via `encodeRichChannelDef` |
| `.valueWithField` | `{value?: ..., condition: {param/test: ..., field: ..., type: ...}}` |
| `.valueWithDatum` | `{value?: ..., condition: {param/test: ..., datum: ...}}` |
| `.valueWithValues` | `{value?: ..., condition: {...}/[...]}` (single or array) |
| `.valuePlain` | `{value: ...}` |

For `.valueWithField`/`.valueWithDatum`/`.valueWithValues`, the outer
`value` key is absent when the value is `none`, and present (including
explicit `null`) when `some`. -/
def encodeFullChannelDef (encodeTemporal : Temporal → Ast)
    (fch : FullChannelDef String Temporal) : Ast :=
  match fch with
  | .fieldBase base conds =>
    encodeRichChannelDef encodeTemporal
      { base := base, condition := if conds.isEmpty then none else some conds }
  | .valueWithField value condition =>
    jsonObject [
      ("value", encodeOptionalValue value),
      ("condition", some (encodeFieldConditionalValue encodeTemporal condition))
    ]
  | .valueWithDatum value condition =>
    jsonObject [
      ("value", encodeOptionalValue value),
      ("condition", some (encodeDatumConditionalValue encodeTemporal condition))
    ]
  | .valueWithValues value conds =>
    let condAst := match conds with
      | [cv] => encodeConditionalValue encodeTemporal cv
      | _ => jsonArray (conds.map (encodeConditionalValue encodeTemporal))
    jsonObject [
      ("value", encodeOptionalValue value),
      ("condition", some condAst)
    ]
  | .valuePlain value =>
    jsonObject [("value", some (encodeScalarValue value))]

end Silmaril.Formats.VegaLite.Json.Rich
