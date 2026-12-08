module

public import Silmaril.Formats.Json.Defs
public import Silmaril.Numeric.Timestamp.Defs

/-! # Vega-Lite specification AST

A typed abstract syntax for Vega-Lite specifications (v5), following the
tutorial at <https://vega.github.io/vega-lite/docs/>. This module defines
the core specification grammar: marks, channels, encoding types, aggregate
operations, transforms, and top-level spec composition.

**Scope.** The AST captures the declarative structure of a Vega-Lite
specification without supplying a renderer, parser, or evaluation semantics.
JSON wire encoding is in `VegaLite.Json`; data source wiring is in
`VegaLite.Data`; temporal bridges are in `VegaLite.Datetime`.

**Spec version.** Vega-Lite 5.x (schema `$schema: https://vega.github.io/schema/vega-lite/v5.json`).
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite

/-- Mark types supported by Vega-Lite. -/
inductive Mark where
  | bar | point | line | area | tick | rect | rule
  | circle | square | text | arc | geoshape | trail | boxplot
  | errorbar | errorband
  deriving DecidableEq, Repr

/-- Measurement types for encoding channels. -/
inductive MType where
  | quantitative
  | nominal
  | ordinal
  | temporal
  deriving DecidableEq, Repr

/-- Aggregate operations (§ transform/aggregate). -/
inductive AggregateOp where
  | count | valid | missing | distinct | sum | product
  | mean | average | variance | variancep | stdev | stdevp
  | stderr | median | q1 | q3 | ci0 | ci1
  | min | max | argmin | argmax | values
  deriving DecidableEq, Repr

/-- Time unit granularity levels from the Vega-Lite spec. -/
inductive TimeUnitGranularity where
  | year | quarter | month | week | day | dayofyear
  | date | hours | minutes | seconds | milliseconds
  | yearquarter | yearquartermonth | yearmonth | yearmonthdate
  | yearmonthdatehours | yearmonthdate_hours_minutes
  | yearmonthdate_hours_minutes_seconds
  | monthdate | monthdatehours | hoursminutes
  | hoursminutesseconds | minutesseconds | secondsmilliseconds
  deriving DecidableEq, Repr

/-- Time units supported by Vega-Lite (§ timeunit). The `utc` flag selects
UTC interpretation; without it the runtime uses local time. -/
structure TimeUnit where
  unit : TimeUnitGranularity
  utc : Bool := false
  deriving DecidableEq, Repr

/-- Sort order for encoding channels. -/
inductive SortOrder where
  | ascending | descending
  deriving DecidableEq, Repr

/-- Scale type for encoding channels. -/
inductive ScaleType where
  | linear | log | pow | sqrt | symlog | identity
  | time | utc | sequential | ordinal | band | point
  | quantile | quantize | threshold
  deriving DecidableEq, Repr

/-- Bin parameters: `true` for default binning or explicit `maxbins`. -/
inductive BinParams where
  | enabled
  | maxbins (n : Nat) (pos : 0 < n)
  | step (s : Int) (pos : 0 < s)
  deriving DecidableEq, Repr

/-- Stack offset type for stacked bar/area charts. -/
inductive StackOffset where
  | zero | normalize | center
  deriving DecidableEq, Repr

/-- An encoding channel definition. The type parameter `F` abstracts over
the field name representation (typically `String`). The parameter `Temporal`
abstracts over the datetime/temporal strategy; the core AST is parametric
in this so that the caller chooses the bridge to existing datetime APIs.

Channels follow the Vega-Lite encoding channel schema: a field, measurement
type, and optional aggregate, bin, timeUnit, sort, scale, and stack. -/
structure ChannelDef (F : Type) (Temporal : Type) where
  field : Option F := none
  type : Option MType := none
  aggregate : Option AggregateOp := none
  bin : Option BinParams := none
  timeUnit : Option TimeUnit := none
  sort : Option SortOrder := none
  scale : Option ScaleType := none
  stack : Option StackOffset := none
  /-- A datum value, used when field is absent. -/
  value : Option (Json.Scalar Json.Decimal) := none
  deriving DecidableEq, Repr

/-- The encoding channels of a unit spec. Each channel is optional. -/
structure Encoding (F : Type) (Temporal : Type) where
  x : Option (ChannelDef F Temporal) := none
  y : Option (ChannelDef F Temporal) := none
  x2 : Option (ChannelDef F Temporal) := none
  y2 : Option (ChannelDef F Temporal) := none
  color : Option (ChannelDef F Temporal) := none
  opacity : Option (ChannelDef F Temporal) := none
  size : Option (ChannelDef F Temporal) := none
  shape : Option (ChannelDef F Temporal) := none
  detail : Option (ChannelDef F Temporal) := none
  text : Option (ChannelDef F Temporal) := none
  tooltip : Option (ChannelDef F Temporal) := none
  row : Option (ChannelDef F Temporal) := none
  column : Option (ChannelDef F Temporal) := none
  order : Option (ChannelDef F Temporal) := none
  facet : Option (ChannelDef F Temporal) := none
  strokeDash : Option (ChannelDef F Temporal) := none
  strokeWidth : Option (ChannelDef F Temporal) := none
  deriving DecidableEq, Repr

/-- A filter predicate in a transform. The type parameter `Temporal` allows
temporal predicates to use the caller's datetime representation. -/
inductive FilterPredicate (F : Type) (Temporal : Type) where
  | fieldEqual (field : F) (value : Json.Scalar Json.Decimal)
  | fieldOneOf (field : F) (values : List (Json.Scalar Json.Decimal))
  | fieldRange (field : F) (min max : Json.Scalar Json.Decimal)
  | fieldGt (field : F) (value : Json.Scalar Json.Decimal)
  | fieldLt (field : F) (value : Json.Scalar Json.Decimal)
  | fieldValid (field : F)
  | temporal (field : F) (value : Temporal)
  | and (left right : FilterPredicate F Temporal)
  | or (left right : FilterPredicate F Temporal)
  | not (pred : FilterPredicate F Temporal)
  deriving DecidableEq, Repr

/-- A single transform step (§ transform). -/
inductive Transform (F : Type) (Temporal : Type) where
  | filter (predicate : FilterPredicate F Temporal)
  | calculate (expr : String) (resultField : F)
  | aggregate (ops : List (AggregateOp × F × F)) (groupby : List F)
  | bin (field : F) (resultField : F) (params : BinParams)
  | timeUnit (unit : TimeUnit) (field : F) (resultField : F)
  | fold (fields : List F) (foldAs : Option (F × F) := none)
  | flatten (fields : List F) (flattenAs : Option (List F) := none)
  | sample (n : Nat)
  | window (ops : List (AggregateOp × F × F)) (groupby : List F)
            (sort : List (F × SortOrder))
  | joinaggregate (ops : List (AggregateOp × F × F)) (groupby : List F)
  | stack (field : F) (groupby : List F) (sort : List (F × SortOrder))
          (offset : StackOffset) (resultField : F × F)
  deriving DecidableEq, Repr

/-- Mark properties for configuring mark appearance. -/
structure MarkDef where
  mark : Mark
  tooltip : Bool := false
  point : Bool := false
  opacity : Option Nat := none  -- 0..100 percentage
  color : Option String := none
  filled : Option Bool := none
  deriving DecidableEq, Repr

/-- Selection types for interactive specifications (§ selection). -/
inductive SelectionType where
  | point | interval
  deriving DecidableEq, Repr

/-- Selection parameter definition. -/
structure SelectionDef (F : Type) where
  name : String
  select : SelectionType
  fields : Option (List F) := none
  deriving DecidableEq, Repr

/-- A repeat mapping for repeat specs. -/
inductive RepeatMapping (F : Type) where
  | fields (fs : List F)
  | rowColumn (row : List F) (column : List F)
  deriving DecidableEq, Repr

/-- Resolve strategy for layered or multi-view specs. -/
inductive ResolveMode where
  | shared | independent
  deriving DecidableEq, Repr

/-- Top-level specification. Parametric in:
- `F`: the field name type (typically `String`)
- `D`: the data source type (see `VegaLite.Data`)
- `Temporal`: the datetime representation (see `VegaLite.Datetime`)

A `Spec` is either a unit spec (mark + encoding over data) or a
composition of specs (layer, hconcat, vconcat, facet, repeat). -/
inductive Spec (F D Temporal : Type) where
  | unit (data : Option D)
         (mark : MarkDef)
         (encoding : Option (Encoding F Temporal))
         (transform : List (Transform F Temporal) := [])
         (params : List (SelectionDef F) := [])
         (width : Option Nat := none)
         (height : Option Nat := none)
         (title : Option String := none)
  | layer (data : Option D)
          (specs : List (Spec F D Temporal))
          (encoding : Option (Encoding F Temporal) := none)
          (width : Option Nat := none)
          (height : Option Nat := none)
          (title : Option String := none)
  | hconcat (specs : List (Spec F D Temporal))
            (title : Option String := none)
  | vconcat (specs : List (Spec F D Temporal))
            (title : Option String := none)
  | facetWrap (data : Option D)
              (facetChannel : ChannelDef F Temporal)
              (spec : Spec F D Temporal)
              (columns : Option Nat := none)
  | «repeat» (data : Option D)
              (mapping : RepeatMapping F)
              (spec : Spec F D Temporal)
  deriving Repr

variable {F Temporal : Type} in
/-- A well-formed unit spec has a mark and at least one encoding channel. -/
def Encoding.hasChannel (enc : Encoding F Temporal) : Prop :=
  enc.x.isSome ∨ enc.y.isSome ∨ enc.color.isSome ∨ enc.size.isSome ∨
  enc.shape.isSome ∨ enc.text.isSome ∨ enc.tooltip.isSome ∨
  enc.row.isSome ∨ enc.column.isSome ∨ enc.detail.isSome ∨
  enc.opacity.isSome ∨ enc.facet.isSome ∨ enc.order.isSome ∨
  enc.x2.isSome ∨ enc.y2.isSome

variable {F Temporal : Type} in
/-- Count the encoding channels present. -/
def Encoding.channelCount (enc : Encoding F Temporal) : Nat :=
  let count {β : Type} (o : Option β) := if o.isSome then 1 else 0
  count enc.x + count enc.y + count enc.x2 + count enc.y2 +
  count enc.color + count enc.opacity + count enc.size + count enc.shape +
  count enc.detail + count enc.text + count enc.tooltip +
  count enc.row + count enc.column + count enc.order + count enc.facet +
  count enc.strokeDash + count enc.strokeWidth

variable {F Temporal : Type} [BEq F] in
/-- Extract all field names referenced by an encoding. -/
def Encoding.fields (enc : Encoding F Temporal) : List F :=
  let collect (o : Option (ChannelDef F Temporal)) := match o with
    | some ch => ch.field.toList
    | none => []
  (collect enc.x ++ collect enc.y ++ collect enc.x2 ++ collect enc.y2 ++
   collect enc.color ++ collect enc.opacity ++ collect enc.size ++
   collect enc.shape ++ collect enc.detail ++ collect enc.text ++
   collect enc.tooltip ++ collect enc.row ++ collect enc.column ++
   collect enc.order ++ collect enc.facet ++
   collect enc.strokeDash ++ collect enc.strokeWidth).eraseDups

end Silmaril.Formats.VegaLite
