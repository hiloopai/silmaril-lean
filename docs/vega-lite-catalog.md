# Vega-Lite formalization catalog

Coverage catalog for the Lean formalization of the
[Vega-Lite](https://vega.github.io/vega-lite/) visualization grammar,
living in `Silmaril.Formats.VegaLite` (region `Formats`).

**Pinned upstream version:** [Vega-Lite v5.21.0](https://github.com/vega/vega-lite/releases/tag/v5.21.0)
(2024-08-28).  Schema: `$schema: https://vega.github.io/schema/vega-lite/v5.json`.
The core PR ([#9654](https://github.com/hiloopai/silmaril-lean/pull/9654)) targets
v5; this catalog documents coverage against that specific release.  Where the
formalization departs from later v5.x or the v6 line, the departure is noted.

**Scope.** The formalization captures the *declarative specification grammar* of
Vega-Lite as a typed abstract syntax tree (AST) in Lean 4.  It does **not**
provide a renderer, evaluation semantics, or interactive runtime.  The AST is
parametric in field names (`F`), data sources (`D`), and temporal strategy
(`Temporal`), and encodes structurally to the existing
`Silmaril.Formats.Json.Ast` via a total, syntax-directed JSON encoder.

**Tutorial alignment.** The worked examples follow the
[Getting Started tutorial](https://vega.github.io/vega-lite/tutorials/getting_started.html)
progression (data, marks, encodings, aggregation, composition) and the
[Data documentation](https://vega.github.io/vega-lite/docs/data.html).

---

## Module layout

| Module | Header | Role |
| --- | --- | --- |
| Core AST | [`VegaLite.Defs`](../Silmaril/Formats/VegaLite/Defs.lean) | Marks, channels, encoding types, aggregate ops, transforms, spec composition |
| Core theorems | [`VegaLite.Thms`](../Silmaril/Formats/VegaLite/Thms.lean) | Channel counting, field extraction, structural invariants |
| Data sources | [`VegaLite.Data.Defs`](../Silmaril/Formats/VegaLite/Data/Defs.lean) | Inline, URL, named data; tabular bridge to `Csv.Typed` |
| Data theorems | [`VegaLite.Data.Thms`](../Silmaril/Formats/VegaLite/Data/Thms.lean) | Row-count, arity, codec round-trips |
| Datetime bridge | [`VegaLite.Datetime.Defs`](../Silmaril/Formats/VegaLite/Datetime/Defs.lean) | `VLDatetime`, `DatetimeStrategy`, projection to `DatetimeInterop.Nanoseconds` |
| Datetime theorems | [`VegaLite.Datetime.Thms`](../Silmaril/Formats/VegaLite/Datetime/Thms.lean) | Epoch-millis totality, component month indexing |
| JSON encoding | [`VegaLite.Json.Defs`](../Silmaril/Formats/VegaLite/Json/Defs.lean) | Structural encoding to `Formats.Json.Ast`, parametric in temporal encoder |
| JSON theorems | [`VegaLite.Json.Thms`](../Silmaril/Formats/VegaLite/Json/Thms.lean) | Encoder injectivity (mark, mtype, aggregate-op) |
| Datetime tests | [`VegaLite.Datetime.Tests`](../Silmaril/Formats/VegaLite/Datetime/Tests.lean) | Wire types, projections, pre-epoch, boundary checks |
| Event stream syntax | [`VegaLite.Event.Defs`](../Silmaril/Formats/VegaLite/Event/Defs.lean) | 24 event types, `EventStream` (event/derived/merge/shorthand), modifiers |
| Event theorems | [`VegaLite.Event.Thms`](../Silmaril/Formats/VegaLite/Event/Thms.lean) | Wire-string round-trip, exhaustiveness |
| Selection parameters | [`VegaLite.Selection.Defs`](../Silmaril/Formats/VegaLite/Selection/Defs.lean) | Rich `Parameter` with configs, bindings, morphisms |
| Selection theorems | [`VegaLite.Selection.Thms`](../Silmaril/Formats/VegaLite/Selection/Thms.lean) | Round-trip identity, config extraction |
| Selection runtime | [`VegaLite.Selection.Runtime.Defs`](../Silmaril/Formats/VegaLite/Selection/Runtime/Defs.lean) | State, matching, Kleene evaluation, step, ordered conditions, `PredicateEnv` (pluggable with `*With` variants) |
| Runtime theorems | [`VegaLite.Selection.Runtime.Thms`](../Silmaril/Formats/VegaLite/Selection/Runtime/Thms.lean) | 23 checked examples, store/evaluation properties |
| Conditional encoding | [`VegaLite.Condition.Defs`](../Silmaril/Formats/VegaLite/Condition/Defs.lean) | `Predicate`, `PredicateComp`, `ConditionTest`, `RichChannelDef`; `FullChannelDef` (field/datum/value forms, ordered arrays, absent≠null) |
| Condition runtime | [`VegaLite.Condition.Runtime`](../Silmaril/Formats/VegaLite/Condition/Runtime.lean) | `evalFullChannelDef`, `FullChannelResult`, `validateConditionalOpt` (condition-only forms) |
| Temporal config | [`VegaLite.Temporal.Defs`](../Silmaril/Formats/VegaLite/Temporal/Defs.lean) | `TemporalConfig` (utcOnly/fixedOffset/ofStrategy), agreement theorems |
| Temporal theorems | [`VegaLite.Temporal.Thms`](../Silmaril/Formats/VegaLite/Temporal/Thms.lean) | Config construction, agreement proofs |
| Rich JSON encoding | [`VegaLite.Json.Rich`](../Silmaril/Formats/VegaLite/Json/Rich.lean) | Encoder for events, selections, conditions (single/array form) |
| Semantic events | [`VegaLite.Events.Defs`](../Silmaril/Formats/VegaLite/Events/Defs.lean) | Typed event grammar, hierarchical event types, stream combinators, selector parser |
| Event trace semantics | [`VegaLite.Events.Trace.Defs`](../Silmaril/Formats/VegaLite/Events/Trace/Defs.lean) | Pure trace evaluation: delivery times, throttle, debounce, between/gate, consume; `evalStreamWith` (timer + consume capability via `EvalConfig`), `evalStream` (legacy specialization) |
| Event trace theorems | [`VegaLite.Events.Trace.Thms`](../Silmaril/Formats/VegaLite/Events/Trace/Thms.lean) | Throttle/debounce identity, embedding-projection agreement, `isDOMSourced` classification, `evalStreamWith_eq_evalStream` |
| Event stream theorems | [`VegaLite.Events.Thms`](../Silmaril/Formats/VegaLite/Events/Thms.lean) | ThrottleParams Option Nat, structural properties |
| Event elaboration | [`VegaLite.Event.Elab`](../Silmaril/Formats/VegaLite/Event/Elab.lean) | Wire→semantic elaboration with typed `ElabError` failures |
| Elab tests | [`VegaLite.Event.Elab.Tests`](../Silmaril/Formats/VegaLite/Event/Elab/Tests.lean) | 30+ checked tests: type mapping, source, shorthand, interval brush, pipeline |
| Temporal capability | [`VegaLite.Datetime.Temporal`](../Silmaril/Formats/VegaLite/Datetime/Temporal.lean) | `TemporalCap`: UTC/fixed-offset/named-zone, DST gap/fold resolution |
| D3 format | [`VegaLite.Datetime.D3Format`](../Silmaril/Formats/VegaLite/Datetime/D3Format.lean) | D3 format pattern classification, parse, format |
| Datetime boundaries | [`VegaLite.Datetime.Boundaries`](../Silmaril/Formats/VegaLite/Datetime/Boundaries.lean) | JS Date range, pre-epoch, precision, timezone model boundaries |
| Temporal runtime examples | [`VegaLite.Examples.TemporalRuntime`](../Silmaril/Formats/VegaLite/Examples/TemporalRuntime.lean) | DST gap/fold, D3 parse→project, legacy bridge exclusion |
| Worked examples | [`VegaLite.Examples`](../Silmaril/Formats/VegaLite/Examples.lean) | 13 tutorial-aligned specs with compiled JSON evidence |
| Condition runtime examples | [`VegaLite.Examples.ConditionRuntime`](../Silmaril/Formats/VegaLite/Examples/ConditionRuntime.lean) | 70+ checked assertions: field/datum/value eval, condition-only validation, schema shapes |
| Rich examples | [`VegaLite.Examples.Rich`](../Silmaril/Formats/VegaLite/Examples/Rich.lean) | 10 interactive examples: selections, conditions, temporal, runtime evaluation, event integration, DST |
| Format parse (datetime) | [`VegaLite.Datetime.FormatParse`](../Silmaril/Formats/VegaLite/Datetime/FormatParse.lean) | `data.format.parse` datetime path: D3 patterned + patternless, directive parsing, cell/row parse, 50+ `#guard` fixtures |
| Keyed transitions | [`VegaLite.Selection.Runtime.KeyedTransitions`](../Silmaril/Formats/VegaLite/Selection/Runtime/KeyedTransitions.lean) | Per-unit point/interval state: indicate/toggle/brush/clear, global replacement, projection to `RuntimeStore` |
| Keyed transition examples | [`VegaLite.Examples.KeyedTransitions`](../Silmaril/Formats/VegaLite/Examples/KeyedTransitions.lean) | 20 checked theorem sections: single/cross-unit, global toggle, adapter agreement, rich tuple types |

All modules are in the `Formats` region
([`regions.toml`](../regions.toml): deps `Prelude`, `Semantics`, `Numeric`,
`Crypto`, `Logic`).

---

## 1. Data: sources, loading, format vs. table semantics

### Vega-Lite data model

Vega-Lite uses a **tabular data model**: each dataset is a collection of records
(rows) with named fields (columns).  Data enters a spec through the `data`
property, which accepts three source alternatives.

§ <https://vega.github.io/vega-lite/docs/data.html>

### Source alternatives

| VL concept | Upstream property | Formalized type | Coverage |
| --- | --- | --- | --- |
| Inline values | `data.values` (array of objects) | `DataSource.inline` → `InlineData` | **Current** |
| URL source | `data.url` with optional `format` | `DataSource.url` → `UrlData` | **Current** (structural; no loader) |
| Named dataset | `data.name` | `DataSource.named` → `NamedData` | **Current** (structural; runtime binding deferred) |
| Sequence generator | `data.sequence` | — | **Deferred** |
| Graticule generator | `data.graticule` | — | **Deferred** |
| Sphere generator | `data.sphere` | — | **Deferred** |
| Top-level `datasets` | `datasets` mapping | — | **Deferred** |

### Declarative source/loading/format semantics

The formalization separates **declarative specification** from **runtime loading**.
`DataSource` names what data a spec requires; it does not execute HTTP fetches,
parse CSV on the wire, or bind named datasets.  This mirrors VL's own separation:
the spec declares; the runtime resolves.

| VL format | `DataFormat` constructor | Notes |
| --- | --- | --- |
| JSON | `.json (property : Option String)` | Optional nested property path |
| CSV | `.csv` | |
| TSV | `.tsv` | |
| DSV | `.dsv (delimiter : Char)` | Single-character delimiter |
| TopoJSON | `.topojson (feature mesh : Option String)` | Mutually exclusive in VL; both carried structurally |

**What is formalized:** the format *declaration* (which format, which options)
and its JSON encoding.  **What is not formalized:** parsing CSV/TSV bytes into
rows, executing the JSON `property` path extraction, or converting TopoJSON to
GeoJSON features.  The `parse` directive (per-field type coercion via JS
`Date.parse`) is deferred.

### Tabular bridge to `Csv.Typed`

Inline data connects to the existing typed relational formalization in
`Silmaril.Formats.Csv.Typed` through a bidirectional bridge:

| Direction | Function | Type |
| --- | --- | --- |
| VL → relational | `convertInlineData` | `VLSchemaDecl → InlineData T → Except TabularError (List (List (Σ kind, Option (ValueType kind))))` |
| Relational → VL | `fromScanTable` | `(Fin w → String) → (encode per column) → Csv.Typed.Table → InlineData T` |
| Observation → VL | `fromObservation` | `Scan.Observation Id Value → (names) → (encode) → InlineData T` |

Column kinds (`VLColumnKind`: `.number`, `.string`, `.boolean`) map VL
measurement types to scalar representations.  Temporal columns are handled
separately through the datetime bridge (§3).

**Row-count preservation:** `fromScanTable_rowCount` proves the bridge preserves
the number of rows.  `ConsistentArity` captures well-formedness (all rows have
the same field count).

### JSON AST representation

Cell values (`CellValue T`) bridge to `Silmaril.Formats.Json.Ast` via the
structural encoder.  Decimal numbers use `Silmaril.Formats.Json.Decimal`
(sign, mantissa, exponent) — the existing JSON number representation.

**Decimal codec gap.** There is no CSV text codec for `Json.Decimal` that
faithfully preserves the exponent.  The DASL binary codec
(`Json.Dasl.decimalCodec`) does; a text codec is deferred.

---

## 2. Marks: primitive and composite

### Mark taxonomy

§ <https://vega.github.io/vega-lite/docs/mark.html>

Vega-Lite v5 defines **primitive marks** (one instance per datum, or contiguous
shapes for `line`/`area`) and **composite marks** (layered macros over
primitives).

#### Primitive marks

| VL mark | `Mark` constructor | Status | Notes |
| --- | --- | --- | --- |
| `bar` | `.bar` | **Current** | Used in tutorial examples 1, 2, 7, 8, 11 |
| `point` | `.point` | **Current** | Used in examples 3, 10 |
| `line` | `.line` | **Current** | Used in examples 4, 5, 6 |
| `area` | `.area` | **Current** | |
| `tick` | `.tick` | **Current** | |
| `rect` | `.rect` | **Current** | |
| `rule` | `.rule` | **Current** | |
| `circle` | `.circle` | **Current** | |
| `square` | `.square` | **Current** | |
| `text` | `.text` | **Current** | |
| `arc` | `.arc` | **Current** | |
| `geoshape` | `.geoshape` | **Current** | Structural only; geographic projection deferred |
| `trail` | `.trail` | **Current** | |
| `image` | — | **Deferred** | Not in v5.21.0 mark enum; added later |

#### Composite marks

| VL mark | `Mark` constructor | Status | Notes |
| --- | --- | --- | --- |
| `boxplot` | `.boxplot` | **Current** | Structural only; expansion to primitives deferred |
| `errorbar` | `.errorbar` | **Current** | Structural only |
| `errorband` | `.errorband` | **Current** | Structural only |

**Chart recipe vs. mark type.** The formalization treats marks as opaque
constructors in the AST.  A "chart recipe" (e.g. a grouped bar chart, a
stacked area chart) emerges from the *combination* of mark + encoding + data
layout, not from the mark type alone.  The worked examples demonstrate several
recipes:

| Recipe | Mark | Key encoding | Example |
| --- | --- | --- | --- |
| Simple bar | `bar` | x:nominal, y:quantitative | #1 |
| Aggregate bar | `bar` | y:aggregate count | #2 |
| Scatter | `point` | x:quantitative, y:quantitative | #3 |
| Temporal line | `line` | x:temporal + timeUnit | #4, #5 |
| Stacked bar | `bar` | x:nominal, y:quantitative, color:nominal | #7 |
| Binned scatter | `point` | x:bin, y:bin, size:count | #10 |

### Mark properties (`MarkDef`)

| Property | Type | Default | Formalized |
| --- | --- | --- | --- |
| `mark` (type) | `Mark` | required | Yes |
| `tooltip` | `Bool` | `false` | Yes |
| `point` | `Bool` | `false` | Yes (line marks with point overlay) |
| `opacity` | `Option Nat` | `none` | Yes (0–100 percentage) |
| `color` | `Option String` | `none` | Yes |
| `filled` | `Option Bool` | `none` | Yes |
| `clip`, `cursor`, `href`, etc. | — | — | **Deferred** |

---

## 3. Temporal treatment and datetime strategy

### Design

§ <https://vega.github.io/vega-lite/docs/datetime.html>,
<https://vega.github.io/vega-lite/docs/timeunit.html>

Vega-Lite datetime literals appear in three forms, all captured by `VLDatetime`:

| VL form | Constructor | Bridge target |
| --- | --- | --- |
| RFC 3339 / ISO 8601 string | `.text (value : String)` | `DatetimeInterop.ofRFC3339` → `Nanoseconds` |
| Component object `{year, month, …}` | `.components (value : DatetimeComponents)` | `Numeric.Gregorian.CivilDate` → epoch day → `Nanoseconds` |
| Epoch milliseconds | `.epochMillis (value : Int)` | Direct: `ms * 1_000_000` → `Nanoseconds` |

### Typed bridge symbols

| Symbol | Type | Bridges to |
| --- | --- | --- |
| `Datetime.project` | `VLDatetime → DatetimeStrategy → Except DatetimeError Nanoseconds` | `DatetimeInterop.Nanoseconds` |
| `Datetime.resolve` | `VLDatetime → DatetimeStrategy → Except DatetimeError ResolvedInstant` | Provenance-tracked instant |
| `Datetime.projectMillis` | `VLDatetime → DatetimeStrategy → Except DatetimeError Int` | JS-compatible millisecond precision |
| `Datetime.projectText` | `String → Except DatetimeError (Projection RFC3339.DateTime)` | `DatetimeInterop.ofRFC3339` |
| `Datetime.projectComponents` | `DatetimeComponents → DatetimeStrategy → Except DatetimeError Nanoseconds` | `Numeric.Gregorian.CivilDate` |
| `Datetime.projectPartial` | `PartialDatetime → DatetimeStrategy → Except DatetimeError Nanoseconds` | Via `toComponents` |
| `Datetime.encodePayload` | `Nanoseconds → DatetimeStrategy → Except DatetimeError Int64` | `DatetimeInterop.encode` |
| `Datetime.ticksToComponents` | `Nanoseconds → DatetimeComponents` | `Gregorian.CivilDate.ofEpochDay` |
| `Datetime.extractTimeUnit` | `Nanoseconds → TimeUnitGranularity → TimeUnitComponents` | Calendar decomposition |
| `Datetime.utcEpochDay` | `String → Except DatetimeError Int` | `RFC3339.DateTime.utcEpochDay` |
| `Datetime.checkPreEpoch` | `Nanoseconds → Bool → Except DatetimeError Unit` | Pre-epoch boundary check |

### Precision and timezone strategy

| Concern | VL runtime | Formalization |
| --- | --- | --- |
| Precision | JavaScript `Date` → millisecond | `DatetimeInterop.Nanoseconds` (nanosecond); precision boundary marked at VL/runtime interface |
| Timezone | `timeUnit` with `utc: true/false` | `DatetimeStrategy.defaultUtc` + `localOffset : Option Int` (minutes); no timezone database assumed |
| Precision cap | ms in JS | `DatetimePrecision` enum: `.second`, `.millisecond`, `.microsecond`, `.nanosecond` via `TickUnit` (`.second` encodes at millis) |

### Existing API connections

The datetime bridge connects to these existing Silmaril modules:

- `Silmaril.Formats.DatetimeInterop.Defs` / `Thms` — nanosecond ticks, projection, encoding
- `Silmaril.Formats.RFC3339.Defs` — RFC 3339 text parsing
- `Silmaril.Formats.ISO8601.Defs` — offset datetime with known offsets
- `Silmaril.Numeric.Gregorian.Defs` — Gregorian calendar (`CivilDate`, `toEpochDay?`, `ofEpochDay`)
- `Silmaril.Numeric.Timestamp.Defs` — `TickUnit`, `ConversionError`
- `Silmaril.Formats.ColumnarTimestamp.Parquet` — `TimeUnit` for payload encoding

---

## 4. Encodings, measurement types, and channel families

### Measurement types (`MType`)

§ <https://vega.github.io/vega-lite/docs/type.html>

| VL type | Constructor | Description | Used in examples |
| --- | --- | --- | --- |
| `quantitative` | `.quantitative` | Continuous numeric | #1–#11 |
| `nominal` | `.nominal` | Unordered categorical | #1, #2, #7, #8, #11 |
| `ordinal` | `.ordinal` | Ordered categorical | (structural) |
| `temporal` | `.temporal` | Date/time | #4, #5 |
| `geojson` | — | Geographic | **Deferred** |

### Channel families

§ <https://vega.github.io/vega-lite/docs/encoding.html>

The `Encoding` structure carries optional `ChannelDef` values for each channel.
The formalization covers the core channel families:

| Family | Channels formalized | Channels deferred |
| --- | --- | --- |
| **Position** | `x`, `y`, `x2`, `y2` | `xError`, `yError`, `xError2`, `yError2` |
| **Position offset** | — | `xOffset`, `yOffset` |
| **Polar** | — | `theta`, `theta2`, `radius`, `radius2` |
| **Geographic** | — | `longitude`, `latitude`, `longitude2`, `latitude2` |
| **Mark property** | `color`, `opacity`, `size`, `shape`, `strokeDash`, `strokeWidth` | `fill`, `stroke`, `fillOpacity`, `strokeOpacity`, `angle` |
| **Text / tooltip** | `text`, `tooltip` | — |
| **Facet** | `row`, `column`, `facet` | — |
| **Detail** | `detail` | — |
| **Order** | `order` | — |
| **Key** | — | `key` |
| **Hyperlink** | — | `href` |
| **Description** | — | `description` |

### Channel definition (`ChannelDef`)

Each channel definition carries:

| Property | Type | Formalized | VL docs |
| --- | --- | --- | --- |
| `field` | `Option F` | Yes | Field name reference |
| `type` | `Option MType` | Yes | Measurement type |
| `aggregate` | `Option AggregateOp` | Yes | Inline aggregate |
| `bin` | `Option BinParams` | Yes | Binning (`.enabled`, `.maxbins`, `.step`) |
| `timeUnit` | `Option TimeUnit` | Yes | Temporal discretization |
| `sort` | `Option SortOrder` | Yes | `.ascending`, `.descending` |
| `scale` | `Option ScaleType` | Yes | Scale type enum |
| `stack` | `Option StackOffset` | Yes | `.zero`, `.normalize`, `.center` |
| `value` | `Option (Json.Scalar)` | Yes | Constant value (datum) |
| `axis` | — | **Deferred** | Axis configuration |
| `legend` | — | **Deferred** | Legend configuration |
| `condition` | `ConditionalValue`, `FullChannelDef` (field/datum/value) | **Current** | Value, field, datum conditional forms with ordered arrays |
| `impute` | — | **Deferred** | Imputation |
| `format` / `formatType` | — | **Deferred** | Display formatting |

### Aggregate operations (`AggregateOp`)

§ <https://vega.github.io/vega-lite/docs/aggregate.html>

All 23 VL v5 aggregate operations are formalized:

`count`, `valid`, `missing`, `distinct`, `sum`, `product`, `mean`, `average`,
`variance`, `variancep`, `stdev`, `stdevp`, `stderr`, `median`, `q1`, `q3`,
`ci0`, `ci1`, `min`, `max`, `argmin`, `argmax`, `values`.

### Scale types (`ScaleType`)

§ <https://vega.github.io/vega-lite/docs/scale.html>

All 15 VL v5 scale types are formalized:

`linear`, `log`, `pow`, `sqrt`, `symlog`, `identity`, `time`, `utc`,
`sequential`, `ordinal`, `band`, `point`, `quantile`, `quantize`, `threshold`.

### Time units (`TimeUnitGranularity`, `TimeUnit`)

§ <https://vega.github.io/vega-lite/docs/timeunit.html>

24 granularity levels covering single-unit (`year`, `quarter`, `month`, `week`,
`day`, `dayofyear`, `date`, `hours`, `minutes`, `seconds`, `milliseconds`) and
multi-unit composites (`yearquarter`, `yearquartermonth`, `yearmonth`,
`yearmonthdate`, `yearmonthdatehours`, etc.).  The `TimeUnit` structure adds an
`utc : Bool` flag; the JSON encoder prepends `"utc"` when set.

---

## 5. Transforms

### Transform coverage

§ <https://vega.github.io/vega-lite/docs/transform.html>

VL v5 defines 19 transform types.  The formalization covers 11:

| VL transform | `Transform` constructor | Status | Notes |
| --- | --- | --- | --- |
| Filter | `.filter` | **Current** | With `FilterPredicate` (field predicates, temporal, boolean combinators) |
| Calculate | `.calculate` | **Current** | Opaque expression string; no VL expression syntax check |
| Aggregate | `.aggregate` | **Current** | `(op, field, as)` triples + `groupby` |
| Bin | `.bin` | **Current** | Field + result field + `BinParams` |
| Time Unit | `.timeUnit` | **Current** | Unit + field + result field |
| Fold | `.fold` | **Current** | Fields + optional key/value names |
| Flatten | `.flatten` | **Current** | Fields + optional output names |
| Sample | `.sample` | **Current** | Row count |
| Window | `.window` | **Current** | Ops + groupby + sort fields |
| Join Aggregate | `.joinaggregate` | **Current** | Ops + groupby (joins back to unaggregated rows) |
| Stack | `.stack` | **Current** | Field + groupby + sort + offset + result fields |
| Density | — | **Deferred** | Kernel density estimation |
| Extent | — | **Deferred** | Min/max computation |
| Impute | — | **Deferred** | Missing value fill |
| Loess | — | **Deferred** | Local regression smoothing |
| Lookup | — | **Deferred** | Cross-dataset join |
| Pivot | — | **Deferred** | Inverse of fold |
| Quantile | — | **Deferred** | Quantile computation |
| Regression | — | **Deferred** | Regression model fitting |

### Filter predicates (`FilterPredicate`)

| Predicate | Constructor | Notes |
| --- | --- | --- |
| Field equality | `.fieldEqual` | Scalar comparison |
| Field one-of | `.fieldOneOf` | Set membership |
| Field range | `.fieldRange` | Min/max bounds |
| Field greater-than | `.fieldGt` | |
| Field less-than | `.fieldLt` | |
| Field valid (not null) | `.fieldValid` | |
| Temporal predicate | `.temporal` | Uses the `Temporal` parameter |
| Boolean and | `.and` | Recursive |
| Boolean or | `.or` | Recursive |
| Boolean not | `.not` | Recursive |
| VL expression string | — | **Deferred** (no expression language parser) |

---

## 6. Spec composition

### Composition operators

§ <https://vega.github.io/vega-lite/docs/composition.html>

| VL operator | `Spec` constructor | Status | Notes |
| --- | --- | --- | --- |
| Unit spec | `.unit` | **Current** | Mark + encoding + data + transforms + params |
| Layer | `.layer` | **Current** | Overlaid views with shared/independent scales |
| Horizontal concat | `.hconcat` | **Current** | Side-by-side views |
| Vertical concat | `.vconcat` | **Current** | Stacked views |
| Facet wrap | `.facetWrap` | **Current** | Data partition → trellis; optional `columns` |
| Repeat | `.repeat` | **Current** | Field-array or row/column repeat |
| General concat | — | **Deferred** | `concat` with `columns` (generalized hconcat/vconcat) |

### Resolve strategies

`ResolveMode` captures `.shared` and `.independent` scale/axis/legend resolution.
The formalization defines the enum; resolve *application* to composed views is
deferred.

---

## 7. State, parameters, selections, events, and runtime

### What belongs to the spec vs. what belongs to the runtime

The VL specification grammar is **declarative**: it describes *what* to
visualize, not *how* to render it.  Interactivity (selections, event streams,
conditional encoding) straddles this boundary: the spec *declares* interactive
parameters; the runtime *executes* them.

§ <https://vega.github.io/vega-lite/docs/selection.html>,
<https://vega.github.io/vega-lite/docs/parameter.html>

### Selection parameters

| VL concept | Formalized type | Status |
| --- | --- | --- |
| Selection type | `SelectionType` (`.point`, `.interval`) | **Current** (simple + rich) |
| Simple selection def | `SelectionDef F` (`name`, `select`, `fields`) | **Current** |
| Rich selection param | `Selection.Parameter F` with `PointConfig`/`IntervalConfig` | **Current** |
| `params` array on unit spec | `Spec.unit … (params : List (SelectionDef F))` | **Current** |
| `encodings` projection | `PointConfig.encodings`, `IntervalConfig.encodings` | **Current** |
| `on` / `clear` event streams | `PointConfig.on/clear`, `IntervalConfig.on/clear` | **Current** (structural) |
| `toggle`, `nearest` (point) | `PointConfig.toggle`, `PointConfig.nearest` | **Current** (structural) |
| `translate`, `zoom` (interval) | `IntervalConfig.translate`, `IntervalConfig.zoom` | **Current** (structural) |
| `resolve` (multi-view) | `SelectionResolve` (global/union/intersect) | **Current** |
| Input bindings | `InputBinding` (6 widgets), `BindingSpec` (scales/legend/input/fields) | **Current** |
| Brush mark config | `BrushConfig` | **Current** |
| Conditional encoding | `ConditionalValue`, `RichChannelDef` (ordered arrays, first-match-wins) | **Current** |
| Predicate composition | `PredicateComp` (leaf/not/and/or), `ConditionTest` (test/param) | **Current** |
| Simple ↔ Rich morphisms | `restrict`/`lift`/`erase` with round-trip proofs | **Current** |
| Selection-driven filter | `PredicateComp` with `ParameterPredicate` | **Current** (structural) |
| Scale binding (pan/zoom) | `BindingSpec.scales` | **Current** (structural) |

### Selection runtime semantics

The runtime module (`Selection.Runtime`) provides executable semantics
for selection state management, predicate evaluation, and conditional
encoding resolution.

| VL concept | Formalized type/function | Status |
| --- | --- | --- |
| Selection state (point tuples) | `SelectionState.points` | **Current** |
| Selection state (interval bounds) | `SelectionState.intervals`, `IntervalBound`, `RangeKind` (4 variants) | **Current** |
| Rich tuple entries (exact/member/range) | `TupleEntry`, `RichTuple`, `richTupleMatches` | **Current** |
| Point matching (subset, toggle) | `tupleMatches`, `hasTuple`, `removeTuple` | **Current** |
| Interval matching (bound checking) | `inBound`, `inAllBounds`, `CellValueOrd` | **Current** |
| Small-step transitions | `step`: indicate, toggle, brush, clear | **Current** |
| Trace execution | `runTrace`, `runTraceEmpty` | **Current** |
| Multi-view resolution (predicate-level) | `resolveMatch`, `resolvePointViews`, `resolveIntervalViews` (per-view disjoint) | **Current** |
| Variable parameter truthiness | `ParamValue`, `isTruthy`, `evalParamCondition` | **Current** |
| Predicate evaluation (Kleene 3-valued) | `evalPredicateComp`, `evalConditionTest` | **Current** |
| Pluggable evaluation | `PredicateEnv` with `evalExpr`/`evalFieldPred` callbacks, `*With` variants, `opaque` specialization | **Current** |
| Explicit unknown handling | `ParamLookupResult`, `lookupExplicit`, `evalParamConditionExplicit` | **Current** |
| Ordered condition precedence | `firstGuardMatch`, `evalOrderedConditions` (early-unknown blocking) | **Current** |
| Unified runtime path | `RuntimeParam`/`RuntimeStore` → `evalConditionTestFull` | **Current** |
| Legacy embedding | `RuntimeStore.ofSelectionStore` (embeds legacy `SelectionStore` into `RuntimeStore`) | **Current** |
| Full channel evaluation | `evalFullChannelDef` (`FullChannelResult`: value/fieldEncoding/datum/noFallback/unknown) | **Current** (via `Condition.Runtime`) |
| Condition-only validation | `validateConditionalOpt` (absent base for `minProperties:1` forms) | **Current** |
| Checked examples | 23 scenarios in `Runtime/Thms` + 70+ in `Examples/ConditionRuntime` | **Current** |

**Provisional semantics** (selection specialist assigned unit-aware fixtures):
`.global` resolution uses first-list convention; disjoint interval union vs
hull/conjoined bounds and correct global replacement in traced state are not
yet tested; same-unit/cross-unit fixtures pending.  `evalParameterPredicate`
treats unknown parameter names as empty store.

### Events

Vega-Lite's event system delegates to Vega's event stream grammar.  The
formalization provides **three layers**: wire AST (Event.Defs), semantic
grammar with typed event hierarchy and selector string parser (Events.Defs),
and pure trace semantics (Events.Trace.Defs).  Wire→semantic elaboration
(Event.Elab) provides a total mapping with typed `ElabError` failures.

| VL concept | Formalized type | Status |
| --- | --- | --- |
| Event types (24 DOM/Vega) | `Event.EventType` | **Current** |
| Event stream (event/derived/merge/shorthand) | `Event.EventStream` | **Current** |
| Stream modifiers | `EventStreamModifiers` (between/filter/debounce/throttle) | **Current** |
| Mark type filter | `MarkTypeFilter` (12 marks + `*` wildcard per Vega v5.30.0) | **Current** |
| Event source | `EventSource` (view/scope) | **Current** |
| Event stream or disabled | `EventStreamOrDisabled` (typed `true` rejection) | **Current** |
| Semantic event types (hierarchical) | `Events.EventType` (pointer/keyboard/touch/drag/wheel/timer) | **Current** |
| Selector string parser | `Events.EventSelector`, `SelectorParser` | **Current** |
| Event trace (pure) | `TimedEvent`, `StreamOutput`, `evalStream`, `applyThrottle`, `applyDebounce` | **Current** |
| Wire→semantic elaboration | `Event.Elab.elaborateStream`, `ElabError` (5 typed failure modes) | **Current** |
| DOM event dispatch / browser propagation | — | **Not modeled** (not claimed) |

### Datetime capability

| VL concept | Formalized type | Status |
| --- | --- | --- |
| Timezone model (UTC/fixed/named) | `TemporalCap`, `TimezoneModel` | **Current** |
| IANA named-zone resolution | `TemporalCap.ofNamedZone` via `NamedZone.resolveLocal` | **Current** |
| DST gap/fold handling | `applyTimezoneModel` with `DatetimeError`, `ResolvePolicy` | **Current** |
| Legacy total bridge | `legacyLocalToUtc?` (excludes named zones, returns `none`) | **Current** |
| D3 numeric format/parse | `D3FormatCap.standard` (strict subset: `%Y %m %d %H %M %S %L %f`) | **Current** |
| D3 locale-dependent directives | — | **Not supplied** (typed `localeRequired` error) |
| `data.format.parse` runtime integration | — | **Not covered** by D3FormatCap |

### What is explicitly deferred or not claimed

| Capability | Reason |
| --- | --- |
| Renderer / view compiler | Semantic evaluation, not grammar |
| Expression language (`expr`) | Pluggable via `PredicateEnv.evalExpr`; not built-in |
| Field predicate evaluation | Pluggable via `PredicateEnv.evalFieldPred`; not built-in |
| Per-channel value types | Conditional values are untyped scalars; channel-type validation deferred |
| Scale domain binding | Requires live scale state |
| Data loading from URL | I/O; spec declares, runtime loads |
| Named dataset binding | Runtime API (`view.insert`) |
| Geographic projections | Coordinate math + projection library |
| Tooltip rendering | DOM interaction |
| Resize / autosize | Layout engine |
| Full VL v5 JSON schema validation | Independent exact-schema validation in progress |
| DOM event dispatch | Not modeled; `SelectionInput` abstracts events |
| D3 locale-dependent formatting | Strict numeric subset only; locale executor not supplied |

---

## 8. Visualization catalog: chart families and data layouts

The worked examples in
[`VegaLite.Examples`](../Silmaril/Formats/VegaLite/Examples.lean) demonstrate
the following chart families, each illustrating a distinct combination of mark
type, encoding pattern, and data layout:

| # | Chart family | Mark | Data layout | Key encodings | JSON encoding |
| --- | --- | --- | --- | --- | --- |
| 1 | Simple bar | `bar` | Inline category × amount | x:nominal, y:quantitative | Schema-valid |
| 2 | Aggregate bar | `bar` | Reuses #1 data | y:aggregate count | Schema-valid |
| 3 | Scatter plot | `point` | Inline x × y numeric | x:quantitative, y:quantitative | Schema-valid |
| 4 | Temporal line | `line` | Inline RFC 3339 dates × value | x:temporal + yearmonth timeUnit, y:quantitative | Schema-valid |
| 5 | UTC temporal | `line` | Inline component datetimes | x:temporal + utc yearquarter | Raw construction (component datetime in inline data not VL-schema-valid) |
| 6 | Layered chart | `bar` + `line` | Reuses #1 data via `layer` | Per-layer encodings | Schema-valid |
| 7 | Stacked bar | `bar` | Inline category × group × value | x:nominal, y:quantitative, color:nominal | Schema-valid |
| 8 | Aggregate transform | `bar` | Reuses #7 data | Explicit `.aggregate` transform → sum | Schema-valid |
| 9 | URL data | `point` | URL (vega-lite/data/cars.json) | x/y:quantitative, color:nominal | Schema-valid |
| 10 | Binned scatter | `point` | URL (cars) | x/y:quantitative + bin, size:count | Schema-valid |
| 11 | Typed table bridge | `bar` | `Csv.Typed.Table` → `fromScanTable` → `InlineData` | x:nominal, y:quantitative | Schema-valid |
| 12 | Typed temporal bridge | `line` | `Csv.Typed.Table` → `fromScanTable` with `projectMillis` encoder (RFC 3339 → epoch millis) | x:temporal + yearmonth, y:quantitative | Schema-valid (epoch millis cells) |
| 13 | Component datetime filter | `line` | Reuses #12 data + temporal equality filter | x:temporal, y:quantitative + `.filter (.temporal ...)` | Schema-valid (DateTime Expression Object in filter) |

### Underlying table models

Each inline example carries data as `InlineData VLDatetime`:
a `List (InlineRow VLDatetime)` where each row is `List (String × CellValue VLDatetime)`.
This is a **row-oriented, dynamically-typed** representation — each cell carries
its own type tag (`number`, `string`, `bool`, `null`, `temporal`).

The typed table bridge (example 11) demonstrates the other direction:
a statically-typed `Csv.Typed.Table` with a declared schema and `Fin`-indexed
column positions is converted to `InlineData` via `fromScanTable`, proving
row-count preservation.

### Chart families by data shape

| Data shape | Chart families | Notes |
| --- | --- | --- |
| Category × value | Simple bar, aggregate bar | One nominal, one quantitative |
| x × y numeric | Scatter, binned scatter | Two quantitative; optional bin |
| Date × value | Temporal line, UTC temporal | Temporal + quantitative; timeUnit discretization |
| Category × group × value | Stacked bar, aggregate transform | Three-column; color encodes group |
| External URL | URL scatter | Structural `DataSource.url`; no inline rows |
| Typed relational table | Table bridge bar | `Csv.Typed.Table` → `InlineData` via `fromScanTable` |
| Typed temporal table | Temporal bridge line | `Csv.Typed.Table` → `fromScanTable` with `projectMillis` encoder (RFC 3339 → epoch millis) |

---

## 9. JSON encoding

### Design

The encoder in [`VegaLite.Json.Defs`](../Silmaril/Formats/VegaLite/Json/Defs.lean) is:

- **Structural** (syntax-directed): each AST node has exactly one encoding
- **Total**: well-formed specs always produce a JSON AST
- **Parametric** in temporal encoding: `encodeTemporal : Temporal → Ast`
- **Non-validating**: does not check mark/encoding compatibility or VL schema conformance

The convenience function `encodeConcreteSpec` wires up `encodeVLDatetime` and
`encodeDataSource` for the standard `ConcreteSpec VLDatetime`.

### Encoder injectivity

[`VegaLite.Json.Thms`](../Silmaril/Formats/VegaLite/Json/Thms.lean) proves:

- `encodeMark_injective`: distinct marks produce distinct strings
- `encodeMType_injective`: distinct measurement types produce distinct strings
- `encodeMark_nonempty`, `encodeMType_nonempty`, `encodeAggregateOp_nonempty`: all
  encodings produce non-empty strings

### Schema validity notes

The encoder outputs structurally correct VL v5 JSON for most constructions.
Known gap: component-form `VLDatetime` in inline data encodes as a JSON object
(`{"year":…,"month":…}`), which VL v5 expects only in filter predicates, scale
domains, and selection parameters — not in `data.values`.  Examples 1–4, 6–11
produce schema-valid JSON; example 5 is a raw construction.

---

## 10. Coverage summary

### By VL v5.21.0 schema area

| Area | Current | Proposed | Deferred |
| --- | --- | --- | --- |
| **Data sources** | inline, url, named | — | sequence, graticule, sphere, datasets |
| **Data formats** | json, csv, tsv, dsv, topojson | — | parse directive, data loading |
| **Marks** (16 total) | 16 (all VL v5 marks) | — | image (later addition), mark property expansion |
| **Measurement types** | 4 (Q/N/O/T) | — | geojson |
| **Encoding channels** (17) | x, y, x2, y2, color, opacity, size, shape, detail, text, tooltip, row, column, order, facet, strokeDash, strokeWidth | — | xOffset, yOffset, theta/radius, lat/lon, fill, stroke, angle, key, href, description, error channels |
| **Aggregate ops** (23) | all 23 | — | — |
| **Scale types** (15) | all 15 | — | — |
| **Time units** (24) | all 24 granularities + utc flag | — | — |
| **Transforms** (11/19) | filter, calculate, aggregate, bin, timeUnit, fold, flatten, sample, window, joinaggregate, stack | — | density, extent, impute, loess, lookup, pivot, quantile, regression |
| **Composition** (6/7) | unit, layer, hconcat, vconcat, facetWrap, repeat | — | general concat |
| **Selections** | point, interval (structural); rich `Selection.Parameter` with `PointConfig`/`IntervalConfig`, event stream bindings (`on`/`clear`), `toggle`/`nearest`/`translate`/`zoom`, `SelectionResolve` (global/union/intersect), `SelectionChannel` projection, `InputBinding` (checkbox/radio/select/range/text/direct), `BindingSpec` (scales/legend/input/fields), `BrushConfig`; **keyed transitions** (`KeyedRuntimeStore`, `keyedStep`, `keyedRunTrace` with global replacement, per-unit toggle, projection to `RuntimeStore`, 20 checked theorem sections) | — | UI dispatch, brush geometry, data-aware membership |
| **Events (wire)** | `Event.EventType` (24 DOM/Vega events), `Event.EventStream` (event/derived/merge/shorthand), `Event.EventStreamModifiers`, `Event.EventSource` (view/scope), `Event.MarkTypeFilter` (12 marks + `*` wildcard), `Event.EventStreamOrDisabled` (typed `true` rejection) | — | — |
| **Events (semantic)** | `Events.EventType` (hierarchical: pointer/keyboard/touch/drag/wheel/timer), `Events.EventStream` (selector/merge/between/filter/throttle/consume/signal/timer), `Events.EventSelector` with checked string parser, `Events.ThrottleParams` | — | Vega expression evaluation |
| **Event trace** | `Events.Trace.RawEvent`, `TimedEvent` (delivery vs payload time), `evalStreamWith` (core, `EvalConfig`-parameterized), `evalStream` (legacy specialization), `applyThrottle` (strict `>`, init −1), `applyDebounce` (scheduler model), `between` (gate with registration-order tie-breaking), `ConsumeEffect` with `ConsumeCapability`, `isDOMSourced`, `vegaConsumePolicy` (opt-in), `generateTimerEventsWithElapsed`/`generateTimerEvents` (test helpers) | — | signal-driven streams |
| **Event elaboration** | `Event.Elab.elaborateStream` (wire→semantic total mapping), `ElabError` (5 typed failure modes), `elaborateVLIntervalDefault`, 30+ checked tests | — | — |
| **Conditions** | `Condition.Predicate` (11 constructors), `PredicateComp`, `ConditionTest`, `ConditionalValue`, `RichChannelDef` (ordered arrays); `FullChannelDef` (field/datum/value forms, absent≠null), `evalFullChannelDef`, `FullChannelResult`, `validateConditionalOpt`, 70+ checked assertions | — | expression language |
| **Simple ↔ Rich** | `Selection.restrict`/`lift`/`erase` morphisms with `restrict_lift` identity proof; `PredicateComp.ofFilter`/`eraseToFilter?` with round-trip theorems; `RichChannelDef.restrict`/`lift` with `restrict_lift` proof | — | — |
| **Datetime bridge** | text, components, epochMillis → Nanoseconds; resolve with provenance; projectMillis; PartialDatetime; WireMonth/Quarter/DayOfWeek; extractTimeUnit; DataFormatParseConfig; pre-epoch boundary check; `TemporalConfig` parametric backend (`utcOnly`/`fixedOffset`/`ofStrategy`), `projectT`/`projectMillisT`/`projectComponentsT` parametric projection, UTC/epoch agreement theorems | — | locale-aware formatting |
| **Temporal capability** | `TemporalCap` (UTC/fixedOffset/namedZone with IANA `NamedZone`), `applyTimezoneModel` (typed `DatetimeError` for gaps, explicit fold policy), `projectWithCap`, `D3FormatCap.standard` (strict numeric subset: `%Y %m %d %H %M %S %L %f`), `legacyLocalToUtc?` (excludes named zones), JS Date boundaries, 30+ `#guard` fixtures; **`data.format.parse`** temporal path (`FormatParse`): directive parsing, D3 patterned + patternless cell parse, row parse, 50+ `#guard` fixtures | — | locale-dependent D3 directives |
| **JSON encoding** | complete structural encoder; **NEW:** rich encoder (`Json.Rich`) for events, selections, conditions, predicates — `encodeEventStream`, `encodeRichParameter`, `encodePredicateComp`, `encodeConditionTest`, `encodeConditionalValue`, `encodeRichChannelDef`, `encodeInputBinding`, `encodeBindingSpec`, `encodeBrushConfig`; opt-in [VL v5.21.0 schema regression](../tests/formats/vega-lite-schema/README.md) (13 cases via Ajv) | — | expression parsing |

### Exact current symbols (from core PR #9654 + rich events/selection/conditions)

| Namespace | Key types / defs |
| --- | --- |
| `VegaLite` | `Mark`, `MType`, `AggregateOp`, `TimeUnitGranularity`, `TimeUnit`, `SortOrder`, `ScaleType`, `BinParams`, `StackOffset`, `ChannelDef`, `Encoding`, `FilterPredicate`, `Transform`, `MarkDef`, `SelectionType`, `SelectionDef`, `RepeatMapping`, `ResolveMode`, `Spec` |
| `VegaLite.Data` | `CellValue`, `InlineRow`, `InlineData`, `DataFormat`, `UrlData`, `NamedData`, `DataSource`, `ConcreteSpec`, `VLColumnKind`, `VLSchemaDecl`, `TabularError`, `convertInlineData`, `fromScanTable`, `fromObservation`, `stringCellCodec`, `boolCellCodec` |
| `VegaLite.Datetime` | `WireMonth`, `WireQuarter`, `DayOfWeek`, `DatetimeComponents`, `PartialDatetime`, `VLDatetime`, `DatetimePrecision`, `DatetimeStrategy`, `DatetimeError`, `InstantProvenance`, `ResolvedInstant`, `TimeUnitToken`, `TemporalParseMode`, `DataFormatParseConfig`, `ParseConfigError`, `TimeUnitComponents`, `project`, `resolve`, `resolvePartial`, `projectMillis`, `projectText`, `projectComponents`, `projectPartial`, `projectEpochMillis`, `encodePayload`, `projectAndEncode`, `utcEpochDay`, `ticksToComponents`, `extractTimeUnit`, `checkPreEpoch`, `validatePattern` |
| `VegaLite.Event` | `EventType` (24), `EventSource`, `MarkTypeFilter` (12), `EventStreamModifiers`, `EventStream` (event/derived/merge/shorthand), `EventStreamOrDisabled`, `defaultClick`, `defaultDblClick`, `defaultMouseover`, `defaultMousedown` |
| `VegaLite.Selection` | `SelectionResolve`, `SelectionChannel`, `InputBinding`, `BindingSpec`, `BrushConfig`, `PointConfig`, `IntervalConfig`, `SelectionConfig`, `Parameter`, `restrict`, `lift`, `erase`, `restrict_lift` |
| `VegaLite.Condition` | `ParameterPredicate`, `Predicate` (11 constructors), `PredicateComp`, `ConditionTest`, `ConditionalValue`, `RichChannelDef`, `FullChannelDef` (field/datum/value), `FieldConditionalValue`, `DatumConditionalValue`, `classifyOuter`, `FullChannelResult`, `evalFullChannelDef`, `validateConditionalOpt`, `PredicateComp.ofFilter`, `eraseToFilter?`, `RichChannelDef.restrict`/`lift` |
| `VegaLite.Temporal` | `TemporalConfig`, `utcOnly`, `fixedOffset`, `ofStrategy`, `toStrategy`, `projectComponentsT`, `projectT`, `projectMillisT` |
| `VegaLite.Json` | `encodeSpec`, `encodeSpecBody`, `encodeConcreteSpec`, `encodeVLDatetime`, `encodeMarkDef`, `encodeEncoding`, `encodeChannelDef`, `encodeTransform`, `encodeDataSource`, `encodeCellValue` |
| `VegaLite.Json.Rich` | `encodeEventStream`, `encodeEventStreamOrDisabled`, `encodeRichParameter`, `encodePointConfig`, `encodeIntervalConfig`, `encodeInputBinding`, `encodeBindingSpec`, `encodeBrushConfig` (Decimal opacity), `encodeSelectionChannel`, `encodeSelectionResolve`, `encodePredicate`, `encodePredicateComp`, `encodeConditionTest`, `encodeConditionalValue`, `encodeRichChannelDef`, `encodeScalarValue`, `encodeFieldConditionalValue`, `encodeDatumConditionalValue`, `encodeFullChannelDef` |

---

## Remaining work

### Closed by this PR (follow-up to #9654)

- [x] **Conditional encoding:** `condition` on channel defs (selection-driven and test predicates) — `Condition.ConditionalValue`, `RichChannelDef`
- [x] **Event stream grammar:** full 3-form Vega event stream AST — `Event.EventStream` (event/derived/merge/shorthand) with 24 event types, source/mark filters, modifiers
- [x] **Rich selection parameters:** full VL v5 `PointConfig`/`IntervalConfig` with event bindings, toggle/nearest/translate/zoom, resolve, brush mark — `Selection.Parameter`
- [x] **Input bindings:** checkbox, radio, select, range, text, direct — `Selection.InputBinding`, `BindingSpec`
- [x] **Predicate composition:** VL v5 algebra with parameter predicates, expressions, lte/gte — `Condition.PredicateComp`
- [x] **Simple ↔ Rich morphisms:** `restrict`/`lift`/`erase` with identity proof; `ofFilter`/`eraseToFilter?` with round-trip theorems
- [x] **Temporal parametrization:** `TemporalConfig` with `utcOnly`/`fixedOffset`/`ofStrategy`, agreement theorems between legacy and parametric paths
- [x] **Rich JSON encoder:** full encoding for events, selections, conditions, predicates, bindings

### Near-term (extends current AST)

- [ ] **Axis / legend configuration:** properties on channel definitions
- [ ] **Expression language:** parsing VL/Vega expression strings (currently opaque)
- [ ] **Additional mark properties:** `clip`, `cursor`, `href`, `strokeCap`, `strokeJoin`
- [ ] **Position offset channels:** `xOffset`, `yOffset` for grouped bars / jittering
- [ ] **Polar channels:** `theta`, `theta2`, `radius`, `radius2` for arc marks
- [ ] **Wire `Spec` with rich selections:** currently `Spec.unit` accepts `List (SelectionDef F)`; a future `RichSpec` variant would accept `List (Selection.Parameter F)` natively

### Medium-term (new modules)

- [ ] **Remaining transforms:** density, extent, impute, loess, lookup, pivot, quantile, regression
- [ ] **Data generators:** sequence, graticule, sphere
- [ ] **Top-level `datasets`:** named reusable inline data
- [ ] **General concat:** `concat` with `columns` parameter
- [ ] **Resolve application:** scale/axis/legend resolution across composed views (the `SelectionResolve` enum is defined; application to multi-view specs is not)
- [ ] **GeoJSON measurement type** and geographic channels
- [x] **Parse directive (temporal):** `data.format.parse` datetime path in `FormatParse.lean`: D3 patterned + patternless cell parse, directive parsing, row parse, 50+ `#guard` fixtures covering UTC/fixed-offset/named-zone, DST gap/fold, bounds checking, null preservation.  Non-temporal parse types (`"number"`, `"boolean"`) remain deferred.
- [x] **IANA zone-aware temporal capability:** `TemporalCap` with `ofNamedZone` (Datetime/Temporal.lean): named-zone resolution via `NamedZone.resolveLocal`, typed `DatetimeError` for gaps, explicit `.earliest`/`.latest` policy for folds.  Exercised in `Examples/TemporalRuntime` and `Examples/Rich` §24.
- [x] **Selection runtime:** executable state machine with store, matching, Kleene evaluation, ordered conditions, pluggable expression evaluation (`PredicateEnv`), legacy embedding, 23+ checked examples.  Single-condition/one-view legacy agreement proved (match/miss/empty + divergence witness for unknown names).  Refined Task goals identify exact remaining boundaries.  **Keyed transitions** (`KeyedTransitions`): per-unit state management with indicate/toggle/brush/clear, global replacement semantics, per-unit toggle for all resolve strategies, projection to `RuntimeStore` for predicate evaluation, 20 checked theorem sections covering single/cross-unit, global toggle, adapter agreement with legacy `step`, rich tuple entry types.  Defines semantics for typed delivered inputs only — no UI dispatch, brush geometry, or data-aware membership.
- [x] **Field/datum conditional forms:** `FullChannelDef` with field/datum/value constructors, `evalFullChannelDef`, condition-only validation, absent≠null, 70+ checked assertions.

### Long-term (semantic layers, explicitly out of current scope)

- [ ] **Renderer / evaluation semantics:** compiling specs to visual output
- [ ] **Data loading:** HTTP fetch, CSV/TSV parsing to rows, TopoJSON → GeoJSON conversion
- [x] **Full VL JSON schema validation:** opt-in pinned VL v5.21.0 schema regression via [`tests/formats/vega-lite-schema/`](../tests/formats/vega-lite-schema/README.md) — 13 cases (12 valid + 1 channel-specific rejection), `encodeFullChannelDef` through total `Json.render`, validated by Ajv against npm `vega-lite@5.21.0` schema
- [ ] **Expression language evaluation:** Vega expression interpreter (pluggable via `PredicateEnv`)
- [ ] **Geographic projections:** coordinate transformation library
- [ ] **Layout engine:** autosize, resize, responsive layout
- [ ] **D3 locale-dependent formatting:** `%B`, `%A`, `%p`, `%x`, `%X` etc. require external locale executor

---

## References

- [Vega-Lite v5.21.0 release](https://github.com/vega/vega-lite/releases/tag/v5.21.0)
- [Vega-Lite v5 JSON schema](https://vega.github.io/schema/vega-lite/v5.json)
- [Getting Started tutorial](https://vega.github.io/vega-lite/tutorials/getting_started.html)
- [Data documentation](https://vega.github.io/vega-lite/docs/data.html)
- [Mark types](https://vega.github.io/vega-lite/docs/mark.html)
- [Encoding channels](https://vega.github.io/vega-lite/docs/encoding.html)
- [Transforms](https://vega.github.io/vega-lite/docs/transform.html)
- [Selection parameters](https://vega.github.io/vega-lite/docs/selection.html)
- [Composition](https://vega.github.io/vega-lite/docs/composition.html)
- [Time units](https://vega.github.io/vega-lite/docs/timeunit.html)
- [Aggregate operations](https://vega.github.io/vega-lite/docs/aggregate.html)
- [Scale types](https://vega.github.io/vega-lite/docs/scale.html)
- Core PR: [#9654](https://github.com/hiloopai/silmaril-lean/pull/9654)
  (`otto/vega-lite-core` → `main`)
