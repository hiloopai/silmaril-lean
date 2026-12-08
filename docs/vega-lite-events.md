# Vega-Lite event stream formalization

Coverage catalog for the Lean formalization of the Vega event stream system
as used by Vega-Lite v5.21.0, living in `Silmaril.Formats.VegaLite.Events`
(region `Formats`).

**Pinned upstream version:** [Vega-Lite v5.21.0](https://github.com/vega/vega-lite/releases/tag/v5.21.0)
(2024-08-28), delegating to Vega v5.30.0 for the event stream runtime.
The event selector grammar follows
[`vega-event-selector` v3.0.1](https://github.com/vega/vega/tree/main/packages/vega-event-selector).

**Scope.** The formalization captures the **declarative event stream grammar**
(both structured-object and string selector forms) and **pure trace semantics**
(evaluation of streams against ordered event traces with no host effects).

**Relationship to core PR #9654.** This module is a new subtree that does
**not** modify any existing `VegaLite` AST, JSON, or Catalog files.  It
imports `VegaLite.Datetime.Defs` for timestamp bridging and `VegaLite.Defs`
for the core `SelectionDef` and `SelectionType` types.

---

## Module layout

| Module | Header | Role |
| --- | --- | --- |
| Event grammar | [`Events.Defs`](../Silmaril/Formats/VegaLite/Events/Defs.lean) | Event types, sources, selectors, streams, signals, selection conditions |
| Event theorems | [`Events.Thms`](../Silmaril/Formats/VegaLite/Events/Thms.lean) | String round-trips, injectivity, throttle invariants |
| Trace semantics | [`Events.Trace.Defs`](../Silmaril/Formats/VegaLite/Events/Trace/Defs.lean) | Raw events, traces, stream evaluation, selection state machine |
| Trace theorems | [`Events.Trace.Thms`](../Silmaril/Formats/VegaLite/Events/Trace/Thms.lean) | Order preservation, empty-trace identity, embedding agreement |
| Trace tests | [`Events.Tests`](../Silmaril/Formats/VegaLite/Events/Tests.lean) | 15 test groups with worked trace examples |

All modules are in the `Formats` region
([`regions.toml`](../regions.toml): deps `Prelude`, `Semantics`, `Numeric`,
`Crypto`, `Logic`).

---

## 1. Event types

### DOM event taxonomy

§ <https://vega.github.io/vega/docs/event-streams/>

| Family | Types | Constructor |
| --- | --- | --- |
| **Pointer/mouse** | mousedown, mouseup, click, dblclick, mousemove, mouseover, mouseout, mouseenter, mouseleave, pointerdown, pointerup, pointermove, pointerover, pointerout, pointerenter, pointerleave | `EventType.pointer` |
| **Touch** | touchstart, touchend, touchmove | `EventType.touch` |
| **Keyboard** | keydown, keyup, keypress | `EventType.keyboard` |
| **Drag** | dragenter, dragleave, dragover, drop | `EventType.drag` |
| **Wheel** | wheel | `EventType.wheel` |
| **Input** | input | `EventType.input` |
| **Timer** | timer (Vega-internal) | `EventType.timer` |
| **Window** | resize | `EventType.resize` |

All event type strings round-trip through `toEventString` / `ofEventString?`
(proved in `Events.Thms`).

---

## 2. Event sources and mark targeting

| Source | Selector prefix | Constructor | Description |
| --- | --- | --- | --- |
| View canvas | (none, default) | `EventSource.view` | Events on the visualization SVG/canvas |
| Browser window | `window:` | `EventSource.window` | Keyboard, resize, global events |
| Named scope | `name:` | `EventSource.scope` | Sub-view in multi-view composition |
| Named mark | `@name:` | `EventSource.markName` | Events on a specific named mark |
| Mark type | `type:` | `EventSource.markType` | Events on all marks of a given type |

Mark types (`MarkType`) match Vega's mark type strings: `arc`, `area`,
`group`, `image`, `line`, `path`, `rect`, `rule`, `shape`, `symbol`,
`text`, `trail`.

---

## 3. Event selector grammar

### String form

```
selector := source? eventType filter* throttle?
source   := "window:" | "view:" | name ":" | "@" name ":"
filter   := "[" expr "]"
throttle := "{" ms ("," ms)? "}"
```

**Print coverage:** `EventSelector.print` renders the full string form.
**Parse coverage:** Deferred (requires a string parser; the structured
object form is the primary API).

### Object form (Vega JSON)

```json
{
  "type": "click",
  "source": "view",
  "markname": "points",
  "marktype": "rect",
  "filter": ["event.shiftKey"],
  "consume": true,
  "throttle": 100,
  "debounce": 200
}
```

Captured by `EventSelector` with all fields.

---

## 4. Event stream combinators

| Combinator | String form | Object form | Constructor |
| --- | --- | --- | --- |
| **Source** | `click` | `{"type": "click"}` | `EventStream.selector` |
| **Merge** | `[click, mousedown]` | `{"merge": [...]}` | `EventStream.merge` |
| **Between/gate** | `[mousedown, mouseup] > mousemove` | `{"between": [...]}` | `EventStream.between` |
| **Filter** | `click[event.shiftKey]` | `{"filter": "..."}` | `EventStream.filterStream` |
| **Throttle** | `click{100}` | `{"throttle": 100}` | `EventStream.throttleStream` |
| **Consume** | (via consume flag) | `{"consume": true}` | `EventStream.consumeStream` |
| **Signal** | — | `{"signal": "name"}` | `EventStream.signal` |
| **Timer** | — | `{"type": "timer", "throttle": ms}` | `EventStream.timerStream` |

---

## 5. Datetime parametrization

Event timestamps use `DatetimeInterop.Nanoseconds` from the existing
datetime formalization.  This bridges naturally to the VL datetime system:

| Concern | Vega runtime | Formalization |
| --- | --- | --- |
| Timestamp precision | JavaScript `Date.now()` → millisecond | `DatetimeInterop.Nanoseconds` (nanosecond) |
| Throttle/debounce intervals | Milliseconds | Stored as `Nat` (ms); bridge via `× 1_000_000` to nanos |
| Timer intervals | Milliseconds | Same bridge |
| Pre-epoch events | Supported | Negative tick values; `checkPreEpoch` from Datetime module |

The `ThrottleParams.throttleNanos` and `.debounceNanos` conversions
bridge millisecond intervals to nanosecond differences for trace evaluation.

---

## 6. Pure trace semantics

### Design

An **event trace** (`EventTrace`) is a finite, time-ordered sequence of
**raw events** (`RawEvent`).  Each raw event carries:
- Timestamp: `DatetimeInterop.Nanoseconds`
- Event type: `EventType`
- Source: `EventSource`
- Optional mark name and type
- Payload: parametric (concrete tests use `Unit`)

### Stream evaluation

`evalStream : EventStream → EventTrace → (evalFilter) → List RawEvent`

Single-pass evaluation with:
- **Selector matching:** type + source + markname + marktype + filters
- **Between/gate:** count opens > closes at each event's timestamp
- **Throttle:** suppress events within `windowNanos` of last emission
- **Debounce:** emit only after `windowNanos` of quiet (look-ahead)
- **Merge:** union of sub-streams, re-sorted by timestamp (stable)
- **Timer generation:** `generateTimerEvents` injects synthetic events

### Equal-timestamp semantics

Events at the same timestamp preserve input order.  This is consistent
with DOM event dispatch (sequential within a microtask) and the Vega
runtime (which processes events in received order).

---

## 7. Selection conditions and state machine

### Selection conditions

`SelectionCondition F`:
- `.param name`: test membership in named selection
- `.not`, `.and`, `.or`: boolean combinators
- `.paramWithEmpty name empty`: selection test with empty-means-all flag

### Extended selection definition

`SelectionDefExt F` extends the core `SelectionDef F` with:
- `on`: event stream binding
- `clear`: clear event binding
- `encodings`: projected channel names
- `toggle`, `nearest`: point selection options
- `translate`, `zoom`: interval selection options
- `resolve`: multi-view resolve strategy

### Embedding and projection

| Direction | Function | Property |
| --- | --- | --- |
| Simple → Extended | `SelectionDefExt.ofSimple` | Adds default (none) event bindings |
| Extended → Simple | `SelectionDefExt.toSimple` | Forgets event bindings |
| Round-trip | `roundtrip_simple` | `toSimple ∘ ofSimple = id` (proved) |

### Selection state machine

| Selection type | State type | Initial | Update events |
| --- | --- | --- | --- |
| Point | `PointSelectionState` (set of IDs) | Empty | Click adds/toggles |
| Interval | `IntervalSelectionState` (ranges per channel) | Empty | Drag updates ranges |

The state machine is **declarative**: it models the state shape and
transition structure but does not evaluate against actual data points.

---

## 8. Worked test catalog

| # | Test group | Count | Key assertion |
| --- | --- | --- | --- |
| 1 | Event type string round-trips | 11 | Parse ∘ print = id |
| 2 | Selector matching | 6 | Type, source, mark name matching |
| 3 | Basic stream evaluation | 2 | Filter to matching events |
| 4 | Merge stream | 1 | Union of two event types |
| 5 | Throttle | 2 | 150ms window suppresses close events |
| 6 | Debounce | 1 | Quiet-window filtering |
| 7 | Between/gate | 2 | Open/close gate transitions |
| 8 | Equal-timestamp ordering | 2 | Input order preserved |
| 9 | Timer generation | 3 | Interval, zero, empty trace |
| 10 | Embedding/projection | 3 | Round-trip identity |
| 11 | Mark type round-trips | 3 | Parse ∘ print for mark types |
| 12 | Throttle param bridge | 4 | Millisecond → nanosecond conversion |
| 13 | Selection condition structure | 1 | Boolean combinator construction |
| 14 | Selector print | 6 | String form rendering |
| 15 | Selection state machine | 2 | Initial state is empty |

Total: 49 assertions, all checked by `#eval` or `example` (kernel reduction).

---

## 9. Coverage summary

### By Vega v5.30.0 event stream feature

| Feature | Status | Notes |
| --- | --- | --- |
| **DOM event types** (27 types) | **Current** | All 27 types enumerated |
| **Event sources** (view, window, scope, mark) | **Current** | 5 source constructors |
| **Mark targeting** (`@markname:`, marktype) | **Current** | In selector and matching |
| **Expression filters** (`[expr]`) | **Current** (structural) | Opaque string; no expression parser |
| **Throttle** (`{ms}`) | **Current** | Trace evaluation with nanosecond bridge |
| **Debounce** (`{0, ms}`) | **Current** | Look-ahead trace evaluation |
| **Merge** (`[s1, s2]`) | **Current** | Stable merge-sort of sub-traces |
| **Between/gate** (`[start, end] > stream`) | **Current** | Open/close counting |
| **Consume** (`consume: true`) | **Current** (structural) | No-op in pure trace; documented |
| **Timer** (`type: timer`) | **Current** | `generateTimerEvents` with interval |
| **Signal streams** (`signal: name`) | **Current** (structural) | Returns `[]` in pure trace; documented |
| **Scale references** | **Current** (structural) | `ScaleRef` type |
| **Selection conditions** | **Current** | param, not, and, or, paramWithEmpty |
| **Selection state machine** | **Current** | Point and interval state types |
| **Extended selection definition** | **Current** | All VL selection options |
| **Embedding/projection** | **Current** | Proved round-trip |
| **Selector string print** | **Current** | Full grammar coverage |
| **Selector string parse** | **Deferred** | Requires string parser |
| **Vega expression evaluation** | **Deferred** | No expression parser |
| **Nested view scope resolution** | **Deferred** | Requires composition tree |
| **Data-aware selection membership** | **Deferred** | Requires data layer |

---

## 10. Explicit exclusions

| Upstream feature | Location in Vega source | Reason for exclusion |
| --- | --- | --- |
| `prevent` on specific event phases | `vega-view/src/events.js` | Phase-level interception is a DOM runtime concern |
| Touch gesture recognition (pinch, swipe) | `vega-view/src/events.js` | Composite gestures are OS/browser-dependent |
| `view.addEventListener` imperative API | `vega-view/View.js` | Imperative API, not declarative grammar |
| Vega expression language evaluation | `vega-expression` | Full expression parser is a separate formalization |
| CSS selector event sources | Custom Vega extensions | Not in pinned v5.30.0 grammar |
| Keyboard `key`/`code` platform mapping | DOM Level 3 Events | Platform-specific; structural in payload |

---

## 11. Integration notes

### Module API

The Events subtree exposes:
- `Silmaril.Formats.VegaLite.Events.Defs`: core types and selectors
- `Silmaril.Formats.VegaLite.Events.Thms`: structural properties
- `Silmaril.Formats.VegaLite.Events.Trace.Defs`: trace evaluation
- `Silmaril.Formats.VegaLite.Events.Trace.Thms`: trace properties
- `Silmaril.Formats.VegaLite.Events.Tests`: executable tests

### Downstream consumers

- **Selection semantics worker:** Can import `Events.Trace.Defs` for
  normalized event/trace types without depending on this branch's
  selection state machine.  The `RawEvent`, `EventTrace`, and
  `evalStream` types are stable interfaces.

- **JSON encoding:** A future `Events.Json` module can encode
  `EventSelector` and `EventStream` to JSON AST using the patterns
  from `VegaLite.Json.Defs`.

- **Conditional encoding:** The `SelectionCondition` and
  `ConditionalChannelDef` types connect to the deferred `condition`
  field on `ChannelDef` without modifying the existing definition.

### Dependencies

```
Events.Defs ← VegaLite.Datetime.Defs ← VegaLite.Defs
Events.Thms ← Events.Defs
Events.Trace.Defs ← Events.Defs
Events.Trace.Thms ← Events.Trace.Defs
Events.Tests ← Events.Trace.Defs
```

No circular dependencies.  No imports from outside the `Formats` region.

---

## References

- [Vega event streams](https://vega.github.io/vega/docs/event-streams/)
- [Vega signals](https://vega.github.io/vega/docs/signals/)
- [Vega-Lite selections](https://vega.github.io/vega-lite/docs/selection.html)
- [Vega-Lite parameters](https://vega.github.io/vega-lite/docs/parameter.html)
- [Vega-Lite conditions](https://vega.github.io/vega-lite/docs/condition.html)
- [`vega-event-selector` source](https://github.com/vega/vega/tree/main/packages/vega-event-selector)
- Core PR: [#9654](https://github.com/hiloopai/silmaril-lean/pull/9654)
  (`otto/vega-lite-core` → `main`)
