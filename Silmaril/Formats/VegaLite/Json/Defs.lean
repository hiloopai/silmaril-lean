module

public import Silmaril.Formats.VegaLite.Data.Defs
public import Silmaril.Formats.VegaLite.Datetime.Defs

/-! # Structural JSON encoding of Vega-Lite specifications

This module provides a structural encoding from the Vega-Lite AST to
`Silmaril.Formats.Json.Ast`, the existing JSON abstract syntax tree.
The encoding follows Vega-Lite v5 JSON schema conventions.

**Design.** The encoding is structural (syntax-directed) and total for
well-formed specs. It does not validate runtime semantics or check
whether a particular mark/encoding combination is meaningful. The
resulting JSON AST can be serialized to wire bytes through the existing
`Silmaril.Formats.JsonWire` modules.

The encoder is parametric in the temporal encoding: the caller supplies
a function `Temporal → Json.Ast` for datetime literals.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Json

open Silmaril.Formats.Json
open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Data
open Silmaril.Formats.VegaLite.Datetime

/-- Convenience: build a JSON string value from a Lean `String`. -/
def jsonString (s : String) : Ast := .scalar (some (.string (stringUnits s)))
def jsonNumber (n : Int) : Ast :=
  .scalar (some (.number ⟨n < 0, n.natAbs, 0⟩))
def jsonBool (b : Bool) : Ast := .scalar (some (.bool b))
def jsonNull : Ast := .scalar none

/-- Encode a JSON object from key-value pairs, filtering out `none` values. -/
def jsonObject (entries : List (String × Option Ast)) : Ast :=
  let present := entries.filterMap fun (k, v) => v.map (stringUnits k, ·)
  .map (Silmaril.Formats.RawSyn.ofEntries present)

/-- Encode a JSON array from a list of values. -/
def jsonArray (items : List Ast) : Ast :=
  .list (items.foldr (fun item acc => .cons item acc) .nil)

/-- Encode a mark type to its JSON string name. -/
def encodeMark : Mark → String
  | .bar => "bar" | .point => "point" | .line => "line"
  | .area => "area" | .tick => "tick" | .rect => "rect"
  | .rule => "rule" | .circle => "circle" | .square => "square"
  | .text => "text" | .arc => "arc" | .geoshape => "geoshape"
  | .trail => "trail" | .boxplot => "boxplot"
  | .errorbar => "errorbar" | .errorband => "errorband"

/-- Encode a measurement type. -/
def encodeMType : MType → String
  | .quantitative => "quantitative"
  | .nominal => "nominal"
  | .ordinal => "ordinal"
  | .temporal => "temporal"

/-- Encode an aggregate operation. -/
def encodeAggregateOp : AggregateOp → String
  | .count => "count" | .valid => "valid" | .missing => "missing"
  | .distinct => "distinct" | .sum => "sum" | .product => "product"
  | .mean => "mean" | .average => "average"
  | .variance => "variance" | .variancep => "variancep"
  | .stdev => "stdev" | .stdevp => "stdevp"
  | .stderr => "stderr" | .median => "median"
  | .q1 => "q1" | .q3 => "q3" | .ci0 => "ci0" | .ci1 => "ci1"
  | .min => "min" | .max => "max"
  | .argmin => "argmin" | .argmax => "argmax" | .values => "values"

/-- Encode a sort order. -/
def encodeSortOrder : SortOrder → String
  | .ascending => "ascending" | .descending => "descending"

/-- Encode a time unit granularity. -/
def encodeTimeUnitGranularity : TimeUnitGranularity → String
  | .year => "year" | .quarter => "quarter" | .month => "month"
  | .week => "week" | .day => "day" | .dayofyear => "dayofyear"
  | .date => "date" | .hours => "hours" | .minutes => "minutes"
  | .seconds => "seconds" | .milliseconds => "milliseconds"
  | .yearquarter => "yearquarter"
  | .yearquartermonth => "yearquartermonth"
  | .yearmonth => "yearmonth" | .yearmonthdate => "yearmonthdate"
  | .yearmonthdatehours => "yearmonthdatehours"
  | .yearmonthdate_hours_minutes => "yearmonthdatehoursminutes"
  | .yearmonthdate_hours_minutes_seconds => "yearmonthdatehoursminutesseconds"
  | .monthdate => "monthdate" | .monthdatehours => "monthdatehours"
  | .hoursminutes => "hoursminutes"
  | .hoursminutesseconds => "hoursminutesseconds"
  | .minutesseconds => "minutesseconds"
  | .secondsmilliseconds => "secondsmilliseconds"

/-- Encode a time unit. -/
def encodeTimeUnit (tu : TimeUnit) : Ast :=
  if tu.utc then
    jsonString ("utc" ++ encodeTimeUnitGranularity tu.unit)
  else
    jsonString (encodeTimeUnitGranularity tu.unit)

/-- Encode a scale type. -/
def encodeScaleType : ScaleType → String
  | .linear => "linear" | .log => "log" | .pow => "pow"
  | .sqrt => "sqrt" | .symlog => "symlog" | .identity => "identity"
  | .time => "time" | .utc => "utc" | .sequential => "sequential"
  | .ordinal => "ordinal" | .band => "band" | .point => "point"
  | .quantile => "quantile" | .quantize => "quantize"
  | .threshold => "threshold"

/-- Encode bin parameters. -/
def encodeBin : BinParams → Ast
  | .enabled => jsonBool true
  | .maxbins n _ => jsonObject [("maxbins", some (jsonNumber n))]
  | .step s _ => jsonObject [("step", some (jsonNumber s))]

/-- Encode a stack offset. -/
def encodeStackOffset : StackOffset → String
  | .zero => "zero" | .normalize => "normalize" | .center => "center"

/-- Encode a mark definition. -/
def encodeMarkDef (md : MarkDef) : Ast :=
  if md.tooltip || md.point || md.opacity.isSome || md.color.isSome || md.filled.isSome then
    jsonObject [
      ("type", some (jsonString (encodeMark md.mark))),
      ("tooltip", if md.tooltip then some (jsonBool true) else none),
      ("point", if md.point then some (jsonBool true) else none),
      ("opacity", md.opacity.map fun n => jsonNumber n),
      ("color", md.color.map jsonString),
      ("filled", md.filled.map jsonBool)
    ]
  else jsonString (encodeMark md.mark)

variable {Temporal : Type} in
/-- Encode a channel definition. The `encodeTemporal` function converts
the caller's temporal values to JSON. -/
def encodeChannelDef (_encodeTemporal : Temporal → Ast)
    (ch : ChannelDef String Temporal) : Ast :=
  jsonObject [
    ("field", ch.field.map jsonString),
    ("type", ch.type.map fun t => jsonString (encodeMType t)),
    ("aggregate", ch.aggregate.map fun a => jsonString (encodeAggregateOp a)),
    ("bin", ch.bin.map encodeBin),
    ("timeUnit", ch.timeUnit.map encodeTimeUnit),
    ("sort", ch.sort.map fun s => jsonString (encodeSortOrder s)),
    ("scale", ch.scale.map fun s => jsonObject [("type", some (jsonString (encodeScaleType s)))]),
    ("stack", ch.stack.map fun s => jsonString (encodeStackOffset s)),
    ("value", ch.value.map fun v => match v with
      | none => jsonNull
      | some (.bool b) => jsonBool b
      | some (.string us) => .scalar (some (.string us))
      | some (.number d) => .scalar (some (.number d)))
  ]

variable {Temporal : Type} in
/-- Encode the full encoding object. -/
def encodeEncoding (encodeTemporal : Temporal → Ast)
    (enc : Encoding String Temporal) : Ast :=
  let encCh := encodeChannelDef encodeTemporal
  jsonObject [
    ("x", enc.x.map encCh), ("y", enc.y.map encCh),
    ("x2", enc.x2.map encCh), ("y2", enc.y2.map encCh),
    ("color", enc.color.map encCh), ("opacity", enc.opacity.map encCh),
    ("size", enc.size.map encCh), ("shape", enc.shape.map encCh),
    ("detail", enc.detail.map encCh), ("text", enc.text.map encCh),
    ("tooltip", enc.tooltip.map encCh), ("row", enc.row.map encCh),
    ("column", enc.column.map encCh), ("order", enc.order.map encCh),
    ("facet", enc.facet.map encCh),
    ("strokeDash", enc.strokeDash.map encCh),
    ("strokeWidth", enc.strokeWidth.map encCh)
  ]

variable {Temporal : Type} in
/-- Encode a cell value to JSON. -/
def encodeCellValue (encodeTemporal : Temporal → Ast)
    (cell : CellValue Temporal) : Ast :=
  match cell with
  | .number d => .scalar (some (.number d))
  | .string s => jsonString s
  | .bool b => jsonBool b
  | .null => jsonNull
  | .temporal t => encodeTemporal t

variable {Temporal : Type} in
/-- Encode an inline row to a JSON object. -/
def encodeInlineRow (encodeTemporal : Temporal → Ast)
    (row : InlineRow Temporal) : Ast :=
  jsonObject (row.map fun (k, v) => (k, some (encodeCellValue encodeTemporal v)))

variable {Temporal : Type} in
/-- Encode inline data to JSON. -/
def encodeInlineData (encodeTemporal : Temporal → Ast)
    (data : InlineData Temporal) : Ast :=
  jsonObject [
    ("values", some (jsonArray (data.values.map (encodeInlineRow encodeTemporal))))
  ]

/-- Encode a data format. -/
def encodeDataFormat : DataFormat → Ast
  | .json prop => jsonObject [
      ("type", some (jsonString "json")),
      ("property", prop.map jsonString)]
  | .csv => jsonObject [("type", some (jsonString "csv"))]
  | .tsv => jsonObject [("type", some (jsonString "tsv"))]
  | .dsv delim => jsonObject [
      ("type", some (jsonString "dsv")),
      ("delimiter", some (jsonString (String.singleton delim)))]
  | .topojson feature mesh => jsonObject [
      ("type", some (jsonString "topojson")),
      ("feature", feature.map jsonString),
      ("mesh", mesh.map jsonString)]

variable {Temporal : Type} in
/-- Encode a data source. -/
def encodeDataSource (encodeTemporal : Temporal → Ast)
    (src : DataSource Temporal) : Ast :=
  match src with
  | .inline data => encodeInlineData encodeTemporal data
  | .url source => jsonObject [
      ("url", some (jsonString source.url)),
      ("format", source.format.map encodeDataFormat)]
  | .named source => jsonObject [("name", some (jsonString source.name))]

variable {Temporal : Type} in
/-- Encode a transform step. -/
def encodeTransform (encodeTemporal : Temporal → Ast)
    (t : Transform String Temporal) : Ast :=
  match t with
  | .filter pred => jsonObject [("filter", some (encodeFilterPred encodeTemporal pred))]
  | .calculate expr resultField =>
    jsonObject [("calculate", some (jsonString expr)),
                ("as", some (jsonString resultField))]
  | .aggregate ops groupby =>
    jsonObject [("aggregate", some (jsonArray (ops.map fun (op, field, as') =>
        jsonObject [("op", some (jsonString (encodeAggregateOp op))),
                     ("field", some (jsonString field)),
                     ("as", some (jsonString as'))]))),
                ("groupby", some (jsonArray (groupby.map jsonString)))]
  | .bin field resultField params =>
    jsonObject [("bin", some (encodeBin params)),
                ("field", some (jsonString field)),
                ("as", some (jsonString resultField))]
  | .timeUnit unit field resultField =>
    jsonObject [("timeUnit", some (encodeTimeUnit unit)),
                ("field", some (jsonString field)),
                ("as", some (jsonString resultField))]
  | .fold fields foldAs =>
    jsonObject [("fold", some (jsonArray (fields.map jsonString))),
                ("as", foldAs.map fun (k, v) =>
                  jsonArray [jsonString k, jsonString v])]
  | .flatten fields flattenAs =>
    jsonObject [("flatten", some (jsonArray (fields.map jsonString))),
                ("as", flattenAs.map fun fs => jsonArray (fs.map jsonString))]
  | .sample n => jsonObject [("sample", some (jsonNumber n))]
  | .window ops groupby sortFields =>
    jsonObject [("window", some (jsonArray (ops.map fun (op, field, as') =>
        jsonObject [("op", some (jsonString (encodeAggregateOp op))),
                     ("field", some (jsonString field)),
                     ("as", some (jsonString as'))]))),
                ("groupby", some (jsonArray (groupby.map jsonString))),
                ("sort", some (jsonArray (sortFields.map fun (f, o) =>
                  jsonObject [("field", some (jsonString f)),
                              ("order", some (jsonString (encodeSortOrder o)))])))]
  | .joinaggregate ops groupby =>
    jsonObject [("joinaggregate", some (jsonArray (ops.map fun (op, field, as') =>
        jsonObject [("op", some (jsonString (encodeAggregateOp op))),
                     ("field", some (jsonString field)),
                     ("as", some (jsonString as'))]))),
                ("groupby", some (jsonArray (groupby.map jsonString)))]
  | .stack field groupby sortFields offset (asStart, asEnd) =>
    jsonObject [("stack", some (jsonString field)),
                ("groupby", some (jsonArray (groupby.map jsonString))),
                ("sort", some (jsonArray (sortFields.map fun (f, o) =>
                  jsonObject [("field", some (jsonString f)),
                              ("order", some (jsonString (encodeSortOrder o)))]))),
                ("offset", some (jsonString (encodeStackOffset offset))),
                ("as", some (jsonArray [jsonString asStart, jsonString asEnd]))]
where
  encodeFilterPred (encodeTemporal : Temporal → Ast) :
      FilterPredicate String Temporal → Ast
    | .fieldEqual field value =>
      jsonObject [("field", some (jsonString field)),
                  ("equal", some (encodeScalar value))]
    | .fieldOneOf field values =>
      jsonObject [("field", some (jsonString field)),
                  ("oneOf", some (jsonArray (values.map encodeScalar)))]
    | .fieldRange field min max =>
      jsonObject [("field", some (jsonString field)),
                  ("range", some (jsonArray [encodeScalar min, encodeScalar max]))]
    | .fieldGt field value =>
      jsonObject [("field", some (jsonString field)),
                  ("gt", some (encodeScalar value))]
    | .fieldLt field value =>
      jsonObject [("field", some (jsonString field)),
                  ("lt", some (encodeScalar value))]
    | .fieldValid field =>
      jsonObject [("field", some (jsonString field)),
                  ("valid", some (jsonBool true))]
    | .temporal field value =>
      jsonObject [("field", some (jsonString field)),
                  ("equal", some (encodeTemporal value))]
    | .and left right =>
      jsonObject [("and", some (jsonArray [
        encodeFilterPred encodeTemporal left,
        encodeFilterPred encodeTemporal right]))]
    | .or left right =>
      jsonObject [("or", some (jsonArray [
        encodeFilterPred encodeTemporal left,
        encodeFilterPred encodeTemporal right]))]
    | .not pred =>
      jsonObject [("not", some (encodeFilterPred encodeTemporal pred))]
  encodeScalar : Scalar Decimal → Ast
    | none => jsonNull
    | some (.bool b) => jsonBool b
    | some (.string us) => .scalar (some (.string us))
    | some (.number d) => .scalar (some (.number d))

/-- Encode a VLDatetime value to JSON using the datetime conventions. -/
def encodeVLDatetime : VLDatetime → Ast
  | .text s => jsonString s
  | .epochMillis ms => jsonNumber ms
  | .components dt => jsonObject [
      ("year", some (jsonNumber dt.year)),
      ("month", some (jsonNumber (dt.month.val + 1))),
      ("date", dt.date.map fun d => jsonNumber d),
      ("hours", if dt.hours.val = 0 then none else some (jsonNumber dt.hours.val)),
      ("minutes", if dt.minutes.val = 0 then none else some (jsonNumber dt.minutes.val)),
      ("seconds", if dt.seconds.val = 0 then none else some (jsonNumber dt.seconds.val)),
      ("milliseconds", if dt.milliseconds.val = 0 then none
                        else some (jsonNumber dt.milliseconds.val)),
      ("utc", if dt.utc then some (jsonBool true) else none)
    ]

variable {Temporal : Type} in
/-- Encode a spec body to JSON without the top-level `$schema` envelope.
Used recursively for nested specs (layer children, concat members, etc.). -/
def encodeSpecBody (encodeTemporal : Temporal → Ast)
    (encodeData : DataSource Temporal → Ast)
    (spec : Spec String (DataSource Temporal) Temporal) : Ast :=
  match spec with
  | .unit data mark encoding transform params width height title =>
    jsonObject [
      ("title", title.map jsonString),
      ("data", data.map encodeData),
      ("mark", some (encodeMarkDef mark)),
      ("encoding", encoding.map (encodeEncoding encodeTemporal)),
      ("transform", if transform.isEmpty then none
                    else some (jsonArray (transform.map (encodeTransform encodeTemporal)))),
      ("params", if params.isEmpty then none
                 else some (jsonArray (params.map fun p => jsonObject [
                   ("name", some (jsonString p.name)),
                   ("select", some (jsonString (match p.select with
                     | .point => "point" | .interval => "interval"))),
                   ("fields", p.fields.map fun fs => jsonArray (fs.map jsonString))
                 ]))),
      ("width", width.map fun w => jsonNumber w),
      ("height", height.map fun h => jsonNumber h)
    ]
  | .layer data specs encoding width height title =>
    jsonObject [
      ("title", title.map jsonString),
      ("data", data.map encodeData),
      ("layer", some (jsonArray (specs.map fun s =>
        encodeSpecBody encodeTemporal encodeData s))),
      ("encoding", encoding.map (encodeEncoding encodeTemporal)),
      ("width", width.map fun w => jsonNumber w),
      ("height", height.map fun h => jsonNumber h)
    ]
  | .hconcat specs title =>
    jsonObject [
      ("title", title.map jsonString),
      ("hconcat", some (jsonArray (specs.map fun s =>
        encodeSpecBody encodeTemporal encodeData s)))
    ]
  | .vconcat specs title =>
    jsonObject [
      ("title", title.map jsonString),
      ("vconcat", some (jsonArray (specs.map fun s =>
        encodeSpecBody encodeTemporal encodeData s)))
    ]
  | .facetWrap data facetChannel innerSpec columns =>
    jsonObject [
      ("data", data.map encodeData),
      ("facet", some (encodeChannelDef encodeTemporal facetChannel)),
      ("spec", some (encodeSpecBody encodeTemporal encodeData innerSpec)),
      ("columns", columns.map fun c => jsonNumber c)
    ]
  | .«repeat» data mapping innerSpec =>
    jsonObject [
      ("data", data.map encodeData),
      ("repeat", some (match mapping with
        | .fields fs => jsonArray (fs.map jsonString)
        | .rowColumn row col => jsonObject [
            ("row", some (jsonArray (row.map jsonString))),
            ("column", some (jsonArray (col.map jsonString)))])),
      ("spec", some (encodeSpecBody encodeTemporal encodeData innerSpec))
    ]

variable {Temporal : Type} in
/-- Encode a top-level specification to JSON.

The `$schema` and `description` fields are added only at the outermost level;
nested specs (layer children, concat members) omit them per the VL v5 schema. -/
def encodeSpec (encodeTemporal : Temporal → Ast)
    (encodeData : DataSource Temporal → Ast)
    (spec : Spec String (DataSource Temporal) Temporal)
    (description : Option String := none) : Ast :=
  let schemaEntry := ("$schema",
    some (jsonString "https://vega.github.io/schema/vega-lite/v5.json"))
  let descEntry := ("description", description.map jsonString)
  match spec with
  | .unit data mark encoding transform params width height title =>
    jsonObject [
      schemaEntry, descEntry,
      ("title", title.map jsonString),
      ("data", data.map encodeData),
      ("mark", some (encodeMarkDef mark)),
      ("encoding", encoding.map (encodeEncoding encodeTemporal)),
      ("transform", if transform.isEmpty then none
                    else some (jsonArray (transform.map (encodeTransform encodeTemporal)))),
      ("params", if params.isEmpty then none
                 else some (jsonArray (params.map fun p => jsonObject [
                   ("name", some (jsonString p.name)),
                   ("select", some (jsonString (match p.select with
                     | .point => "point" | .interval => "interval"))),
                   ("fields", p.fields.map fun fs => jsonArray (fs.map jsonString))
                 ]))),
      ("width", width.map fun w => jsonNumber w),
      ("height", height.map fun h => jsonNumber h)
    ]
  | .layer data specs encoding width height title =>
    jsonObject [
      schemaEntry, descEntry,
      ("title", title.map jsonString),
      ("data", data.map encodeData),
      ("layer", some (jsonArray (specs.map fun s =>
        encodeSpecBody encodeTemporal encodeData s))),
      ("encoding", encoding.map (encodeEncoding encodeTemporal)),
      ("width", width.map fun w => jsonNumber w),
      ("height", height.map fun h => jsonNumber h)
    ]
  | .hconcat specs title =>
    jsonObject [
      schemaEntry, descEntry,
      ("title", title.map jsonString),
      ("hconcat", some (jsonArray (specs.map fun s =>
        encodeSpecBody encodeTemporal encodeData s)))
    ]
  | .vconcat specs title =>
    jsonObject [
      schemaEntry, descEntry,
      ("title", title.map jsonString),
      ("vconcat", some (jsonArray (specs.map fun s =>
        encodeSpecBody encodeTemporal encodeData s)))
    ]
  | .facetWrap data facetChannel innerSpec columns =>
    jsonObject [
      schemaEntry, descEntry,
      ("data", data.map encodeData),
      ("facet", some (encodeChannelDef encodeTemporal facetChannel)),
      ("spec", some (encodeSpecBody encodeTemporal encodeData innerSpec)),
      ("columns", columns.map fun c => jsonNumber c)
    ]
  | .«repeat» data mapping innerSpec =>
    jsonObject [
      schemaEntry, descEntry,
      ("data", data.map encodeData),
      ("repeat", some (match mapping with
        | .fields fs => jsonArray (fs.map jsonString)
        | .rowColumn row col => jsonObject [
            ("row", some (jsonArray (row.map jsonString))),
            ("column", some (jsonArray (col.map jsonString)))])),
      ("spec", some (encodeSpecBody encodeTemporal encodeData innerSpec))
    ]

/-- Convenience: encode a concrete spec with VLDatetime temporal values. -/
def encodeConcreteSpec (spec : ConcreteSpec VLDatetime)
    (description : Option String := none) : Ast :=
  encodeSpec encodeVLDatetime (encodeDataSource encodeVLDatetime) spec description

end Silmaril.Formats.VegaLite.Json
