# Vega-Lite event stream formalization

Coverage catalog for the Lean formalization of the Vega event stream system
as used by Vega-Lite v5.21.0, living in `Silmaril.Formats.VegaLite.Events`
(region `Formats`).

**Pinned upstream version:** [Vega-Lite v5.21.0](https://github.com/vega/vega-lite/releases/tag/v5.21.0)
(2024-08-28), delegating to Vega v5.30.0 for the event stream runtime.
The event selector grammar follows
[`vega-event-selector` v3.0.1](https://github.com/vega/vega/tree/main/packages/vega-event-selector).

**Scope.** The formalization captures the **declarative event stream grammar**
(both structured-object and string selector forms, with a checked string parser)
and **pure trace semantics** (evaluation of streams against ordered event traces
with explicit delivery times, no host effects).

**Relationship to core PR #9654.** This module is a new subtree that does
**not** modify any existing `VegaLite` AST, JSON, or Catalog files.  It
imports `VegaLite.Datetime.Defs` for timestamp bridging and `VegaLite.Defs`
for the core `SelectionDef` and `SelectionType` types.

---

## Module layout

| Module | Header | Role |
| --- | --- | --- |
| Event grammar | [`Events.Defs`](../Silmaril/Formats/VegaLite/Events/Defs.lean) | Event types, sources, selectors, streams, signals, selection conditions, **selector string parser** |
| Event theorems | [`Events.Thms`](../Silmaril/Formats/VegaLite/Events/Thms.lean) | String round-trips, injectivity, throttle invariants |
| Trace semantics | [`Events.Trace.Defs`](../Silmaril/Formats/VegaLite/Events/Trace/Defs.lean) | Raw events, **timed events**, traces, stream evaluation with **delivery times**, **consume effects** |
| Trace theorems | [`Events.Trace.Thms`](../Silmaril/Formats/VegaLite/Events/Trace/Thms.lean) | Order preservation, empty-trace identity, embedding agreement |
| Trace tests | [`Events.Tests`](../Silmaril/Formats/VegaLite/Events/Tests.lean) | 29 test groups with worked trace examples |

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
selector := source? eventType filter* throttle? consume?
source   := "window:" | "view:" | name ":" | "@" name ":"
filter   := "[" expr "]"
throttle := "{" ms ("," ms)? "}"
consume  := "!"
```

**Print coverage:** `EventSelector.print` renders the full string form.
**Parse coverage:** `EventStream.parse` parses the full string grammar
with typed errors (`SelectorParseError`), including:
- Bracket-aware recursive merge: `[click, keydown, mousemove]`
- Between/gate: `[mousedown, mouseup] > mousemove`
- Consume wrapping: `click!` → `.consumeStream (.selector ...)`
- VL interval default: `[pointerdown, window:pointerup] > window:pointermove!`
- Throttle/debounce pipeline: `click{100}` → `.throttleStream (.selector ...)`
- Nested brackets (recursive descent with fuel bound)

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
| **Signal** | -- | `{"signal": "name"}` | `EventStream.signal` |
| **Timer** | -- | `{"type": "timer", "throttle": ms}` | `EventStream.timerStream` |

---

## 5. Datetime parametrization

Event timestamps use `DatetimeInterop.Nanoseconds` from the existing
datetime formalization.  This bridges naturally to the VL datetime system:

| Concern | Vega runtime | Formalization |
| --- | --- | --- |
| Timestamp precision | JavaScript `Date.now()` → millisecond | `DatetimeInterop.Nanoseconds` (nanosecond) |
| Throttle/debounce intervals | Milliseconds | Stored as `Option Nat` (ms); bridge via `* 1_000_000` to nanos |
| Timer intervals | Milliseconds | Same bridge |
| Pre-epoch events | Supported | Negative tick values; `checkPreEpoch` from Datetime module |
| **No modifier vs explicit 0** | Absent vs `{0}` | `none` = identity (operator absent); `some 0` = strict `> 0` |
| **Init `-1`** | ms in `Date.now()` space | `-1` in clock units (ms or ns); see **Clock projection** below |

The `ThrottleParams.throttleNanos` and `.debounceNanos` conversions
return `Option Int`: `none` when no modifier was specified (operator absent
from pipeline), `some nanos` when explicitly set (including explicit 0).

**DebouncePolicy.** The `applyDebounce` function accepts a `DebouncePolicy`
parameter (default `.flushAll`): `.flushAll` delivers the last pending event
at its deadline (matches Vega's `setTimeout`); `.noFlush` discards pending
events at trace end (strict online model).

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

### Delivery time vs payload time

A **timed event** (`TimedEvent`) pairs a raw event with a **delivery time**.
The delivery time is when the event reaches downstream operators:
- **Immediate delivery:** `deliveryTime = timestamp` (selector, filter, merge)
- **Debounced delivery:** `deliveryTime = timestamp + debounceWindow` (deadline)

Downstream operators (throttle, gate) use delivery times for timing decisions,
not payload times.

### Stream evaluation

**Core evaluator:** `evalStreamWith : EvalConfig P -> EventStream -> EventTrace -> (evalFilter) -> StreamOutput`

One evaluator body, parameterized by `EvalConfig`:
- **Timer events:** `config.timerEvents intervalMs` returns host-provided
  timer event list.  `generateTimerEventsWithElapsed` is a named test
  helper (binary: timestamp + elapsed); `generateTimerEvents` wraps it
  with a unary callback (legacy API).  Neither is the default schedule.
- **Consume capability:** ALL consumed events produce `ConsumeEffect`.
  `ConsumeEffect.capability` classifies supported vs unsupported.
  `config.consumePolicy` is an explicit host predicate; the default
  (all `.supported`) assumes DOM-sourced events.  The opt-in
  `vegaConsumePolicy` distinguishes timer (synthetic) vs DOM events
  but does not replay host errors or guarantee execution order.

**Legacy specialization:** `evalStream : EventStream -> EventTrace -> (evalFilter) -> StreamOutput`

Delegates to `evalStreamWith (.legacy P)` — no body duplication.
Agreement is definitional (`Thms.evalStreamWith_eq_evalStream`).

Returns a `StreamOutput` containing:
- `deliveries : List (TimedEvent P)` -- events with delivery times
- `consumeEffects : List (ConsumeEffect P)` -- host-side effects (with capability)

### Clock projection (ThrottleClock)

Vega's throttle uses `Date.now()` which returns integer milliseconds.
The formalization stores timestamps as nanoseconds.  `ThrottleClock`
controls how delivery times and windows are compared:

| Clock mode | Quantization | Init | Vega-faithful? |
| --- | --- | --- | --- |
| `.millisecond` (default) | `ns / 1_000_000` (integer truncation) | `-1` ms | **Yes** — exactly reproduces `Date.now()` behavior |
| `.nanosecond` | identity | `-1` ns | No — simpler model, finer-grained |

**Divergence.**  The two modes agree when all timestamps are ms-aligned
(integer multiples of 1,000,000 ns).  They diverge at sub-ms boundaries:

> Events at 1000 ms and 1001.000001 ms, pause = 1 ms:
> - ms mode: `1001 - 1000 = 1`, strict `1 > 1` false → **suppressed**
> - ns mode: `1001000001 - 1000000000 = 1000001`, `1000001 > 1000000` → **passes**

The ns evaluator is NOT a refinement of the ms evaluator.  It is a
distinct named policy, included for cases where finer-grained comparison
is useful (e.g., testing ordering invariants without ms quantization
noise).  When Vega faithfulness is required, use the default `.millisecond`.

**Init `-1` semantics.**  Init is `-1` in clock units (not quantized from ns).
Lean's integer division truncates toward zero (`(-1 : Int) / 1000000 = 0`),
so the init must be set directly as `-1` in the target unit, not derived.

### Throttle semantics (Vega v5.30.0)

Matches `packages/vega-dataflow/src/EventStream.js`:
- **Strict `>`:** `(deliveryTime - lastEmitTime) > pause` (in clock units)
- **Init `-1`:** `lastEmitTime` starts at -1 in clock units
- **Clock:** configurable via `ThrottleClock` (see above); default `.millisecond`
- Throttle does not delay events; it filters them in place

### Debounce semantics (explicit scheduler)

Replaces the look-ahead filter with an explicit scheduler model:
- Each event schedules delivery at `deliveryTime + debounceWindow`
- If a new event arrives before the deadline, the timer is cancelled
- The final event fires at its deadline (**finite horizon**)
- Delivery time reflects the actual deadline, not the payload time

### Pipeline order (Vega v5.30.0 stream.js)

Matches `packages/vega-runtime/src/stream.js` construction order:
1. Source matching (`ctx.events(source, type, filter)`)
2. Between (`.between(start, end)`)
3. Filter (`.filter(expr)`) — redundant defensive filter pass
4. Throttle (`.throttle(pause)`)
5. Debounce (`.debounce(delay)`)
6. Consume (`.consume(true)`)

The `.selector` evaluator performs only step 1.  Steps 2–6 are separate
`EventStream` combinators.  `EventStream.parse` wraps active throttle
params in `.throttleStream` automatically.

### Between/gate semantics (handler registration)

Gates use handler-registration order, matching Vega's runtime model:
- The start handler is registered before the end handler
- At equal timestamps within this construct, the start handler fires first
  (gate opens before close).  This is **per-construct registration order**,
  not a universal start-before-end guarantee across distinct source callbacks.
- An inner event passes only if the gate is open at its delivery time
- The gate starts closed

### Consume semantics (pipeline-scoped, capability-typed)

Consume produces explicit `ConsumeEffect` outputs for **every** delivered event:
- `preventDefault : Bool := true`
- `stopPropagation : Bool := true`
- `capability : ConsumeCapability` — `.supported` or `.unsupported reason`

Both effects are invoked **after** the downstream handler receives the event
(Vega v5.30.0 semantics).  `EventStream.receive` calls `evt.preventDefault()`
**without guard**: on synthetic events (timer `{timestamp, elapsed}` plain
objects) this is a TypeError — the method is undefined.  The host
(browser error handler) catches/logs this separately.

**`ConsumeEffect.capability`** classifies each effect:
- `.supported`: real DOM event, consume will execute normally
- `.unsupported reason`: synthetic event, consume will TypeError at host

The classification comes from `EvalConfig.consumePolicy` (explicit host
predicate).  `vegaConsumePolicy` is a named opt-in policy that returns
`.unsupported` for timer events (synthetic, `preventDefault` undefined).
The default policy (all `.supported`) assumes DOM-sourced events where
`preventDefault` is available.  The opt-in policy distinguishes timer
vs assumed-DOM events but does not replay host errors or guarantee
execution order.

**Scope.**  For between selectors (e.g., `[pointerdown, window:pointerup] >
window:pointermove!`), consume wraps the **between** combinator, not the inner
selector.  This matches the Vega v5.30.0 `stream.js` pipeline order
(source → between → throttle → consume): only events that pass the gate
produce consume effects.  Events before the gate opens or after it closes
are suppressed by the gate and never reach the consume wrapper.

### Equal-timestamp semantics

Events at the same timestamp preserve input order.  This is consistent
with DOM event dispatch (sequential within a microtask) and the Vega
runtime (which processes events in received order).

---

## 7. Selection conditions and extended definitions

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
| Simple -> Extended | `SelectionDefExt.ofSimple` | Adds default (none) event bindings |
| Extended -> Simple | `SelectionDefExt.toSimple` | Forgets event bindings |
| Round-trip | `roundtrip_simple` | `toSimple . ofSimple = id` (proved) |

### Selection state machine

**Not in this module.** Selection state (`SelectionState`, `PointSelectionState`,
`IntervalSelectionState`) is owned by a separate worker and is not
duplicated here.  This module provides the event delivery pipeline only.

---

## 8. Worked test catalog

| # | Test group | Count | Key assertion |
| --- | --- | --- | --- |
| 1 | Event type string round-trips | 11 | Parse . print = id |
| 2 | Selector matching | 6 | Type, source, mark name matching |
| 3 | Basic stream evaluation | 2 | Filter to matching events |
| 4 | Merge stream | 1 | Union of two event types |
| 5 | Throttle (absolute origin, strict >) | 3 | [1000,1100,1101,1150,1202] pause=100 → [1000,1101,1202] |
| 6 | Debounce (explicit scheduler) | 2 | Delivery at deadline, finite horizon |
| 6a | Throttle→debounce pipeline | 3 | throttle 100→debounce 200: only 1101 at 1301ms |
| 7 | Between/gate (handler registration) | 2 | Open/close gate transitions |
| 8 | Equal-timestamp ordering | 2 | Input order preserved |
| 9 | Timer generation | 3 | Interval, zero, empty trace |
| 10 | Embedding/projection | 3 | Round-trip identity |
| 11 | Mark type round-trips | 3 | Parse . print for mark types |
| 12 | Throttle param bridge (Option) | 8 | `Option Nat` → `Option Int` nanos; `none` vs `some 0` |
| 13 | Selection condition structure | 1 | Boolean combinator construction |
| 14 | Selector print | 8 | String form rendering; explicit zero `{0}` |
| 15 | Consume effects | 3 | preventDefault + stopPropagation generation |
| 16 | Delivery time visibility | 1 | Debounce shifts delivery time via .throttleStream wrapper |
| 17 | Throttle init -1 boundary | 2 | Small vs large timestamp behavior |
| 18 | Selector string parser | 10 | Typed errors; throttle→.throttleStream; explicit zero `{0}` |
| 18a | Bracket parser: merge | 2 | `[click, keydown]` → `.merge`; three-way merge |
| 18b | Bracket parser: between | 2 | `[mousedown, mouseup] > mousemove`; VL interval default |
| 18c | Bracket parser: consume | 2 | `click!` → `.consumeStream`; `click{100}!` pipeline |
| 19 | Merge (no dedup) | 2 | Same event via two branches → 2 deliveries |
| 20 | Explicit tie fixtures | 4 | Per-construct registration order; open-before-close at ties |
| 21 | StreamOutput helpers | 2 | events extraction, empty output |
| 22 | DebouncePolicy | 4 | `.flushAll` vs `.noFlush`; burst with gap |
| 23 | Explicit zero debounce | 2 | `windowNanos = 0` suppresses same-time, passes distinct |
| 24 | Independent between constructs | 1 | Two independent gates don't interfere |
| 25 | Parsed between + evalStream | 1 | VL interval default parse → eval integration |
| 26 | Clock projection: near-epoch | 2 | t=0, pause=1ms → both clocks suppress; t=0, pause=0 → both pass |
| 27 | Clock projection: ms/ns divergence | 1 | 1000ms vs 1001.000001ms, pause=1ms: ms suppresses, ns passes |
| 28 | Consume scope: gated only | 2 | Events outside gate produce zero consume effects |
| 29 | Existing throttle: ms-aligned | 1 | ms and ns clocks agree on ms-aligned timestamps |
| 30 | Timer stream (explicit host deliveries) | 4 | Host-provided events keyed by interval; `evalStream` returns empty |
| 31 | Consume capability typing | 3 | Timer→`.unsupported`, legacy→`.supported`, mixed merge typed |
| 32 | Timer under modifier | 2 | Throttle 150ms on 100ms timer→3 events; debounce 120ms→1 event |
| 33 | Evaluator agreement + timer through selector | 3 | Raw timer in trace via selector; legacy=`evalStreamWith`; policy comparison |
| 34 | `isDOMSourced` predicate | 4 | Kernel-verified: timer=false, click/keydown/wheel=true |
| 35 | `ConsumeCapability` | 2 | Kernel-verified: `.supported`→true, `.unsupported`→false |

Total: 120+ assertions, all checked by `example` (kernel reduction) or
`#guard` (interpreter evaluation).

---

## 9. Coverage summary

### By Vega v5.30.0 event stream feature

| Feature | Status | Notes |
| --- | --- | --- |
| **DOM event types** (27 types) | **Current** | All 27 types enumerated |
| **Event sources** (view, window, scope, mark) | **Current** | 5 source constructors |
| **Mark targeting** (`@markname:`, marktype) | **Current** | In selector and matching |
| **Expression filters** (`[expr]`) | **Current** (structural) | Opaque string; no expression parser |
| **Throttle** (`{ms}`) | **Current** | Strict `>`, init `-1`, `ThrottleClock` (Vega v5.30.0) |
| **Debounce** (`{0, ms}`) | **Current** | Explicit scheduler, delivery at deadline |
| **Merge** (`[s1, s2]`) | **Current** | Stable merge-sort; no dedup (Vega v5.30.0) |
| **Between/gate** (`[start, end] > stream`) | **Current** | Handler-registration order, tie-breaking |
| **Consume** (`consume: true`) | **Current** | Explicit `ConsumeEffect` (preventDefault + stopPropagation) |
| **Timer** (`type: timer`) | **Current** | Explicit host deliveries via `EvalConfig.timerEvents`; `generateTimerEventsWithElapsed`/`generateTimerEvents` as test helpers |
| **Consume capability** (typed effects) | **Current** | `ConsumeEffect.capability` classifies supported/unsupported; `vegaConsumePolicy` opt-in |
| **Signal streams** (`signal: name`) | **Current** (structural) | Returns empty in pure trace; documented |
| **Scale references** | **Current** (structural) | `ScaleRef` type |
| **Selection conditions** | **Current** | param, not, and, or, paramWithEmpty |
| **Selection state machine** | **Separate worker** | Not in this module; avoids duplication |
| **Extended selection definition** | **Current** | All VL selection options |
| **Embedding/projection** | **Current** | Proved round-trip |
| **Selector string print** | **Current** | Full grammar coverage |
| **Selector string parse** | **Current** | Full grammar: bracket merge/between, consume, recursive |
| **Delivery time model** | **Current** | `TimedEvent` with separate delivery time |
| **Stream output model** | **Current** | `StreamOutput` with deliveries + effects |
| **Vega expression evaluation** | **Deferred** | No expression parser |
| **Nested view scope resolution** | **Deferred** | Requires composition tree |
| **Data-aware selection membership** | **Deferred** | Requires data layer |

### Modeling assumptions

| Assumption | Scope | Rationale |
| --- | --- | --- |
| **Interval identity** | `generateTimerEventsWithElapsed` | Events are placed at exact multiples of the interval from trace start. Real host timers (`setInterval`) may drift due to scheduling jitter and event loop delays. |
| **Nondecreasing host timestamps** | Timer events, `ThrottleClock` | Generated timestamps are monotonically nondecreasing. Real `Date.now()` is assumed nondecreasing but host clock adjustments (NTP step, manual set) are not modeled. |
| **FIFO trace/input order** | `evalStream`, `evalStreamWith` | Events in the trace are processed in list order. The model does not reorder events by timestamp or handle out-of-order delivery. |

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
- `Silmaril.Formats.VegaLite.Events.Defs`: core types, selectors, **string parser**
- `Silmaril.Formats.VegaLite.Events.Thms`: structural properties
- `Silmaril.Formats.VegaLite.Events.Trace.Defs`: trace evaluation with
  **timed events**, **stream output**, **`ConsumeCapability`**, **`evalStreamWith`**
  (core evaluator), **`evalStream`** (legacy specialization),
  **`vegaConsumePolicy`** (opt-in named policy)
- `Silmaril.Formats.VegaLite.Events.Trace.Thms`: trace properties,
  **`evalStreamWith_eq_evalStream`** (agreement), **`vegaConsumePolicy_timer`** /
  **`vegaConsumePolicy_nonTimer`** (capability classification)
- `Silmaril.Formats.VegaLite.Events.Tests`: executable tests

### Downstream consumers

- **Selection semantics worker:** Can import `Events.Trace.Defs` for
  normalized event/trace types without depending on this module's
  selection state machine (which was removed to avoid duplication).
  The `RawEvent`, `TimedEvent`, `EventTrace`, `StreamOutput`,
  `evalStream`, and `evalStreamWith` types are stable interfaces.

- **JSON encoding:** A future `Events.Json` module can encode
  `EventSelector` and `EventStream` to JSON AST using the patterns
  from `VegaLite.Json.Defs`.

- **Wire grammar interop (#9769):** The public encoded AST from
  `VegaLite.Event.Defs` (wire grammar) maps to `Events.Defs` (semantic
  grammar) through adapter functions on `EventType` and `EventSource`.
  The trace evaluator (`evalStream`) runs against models emitted by
  the wire grammar encoder.

- **Conditional encoding:** The `SelectionCondition` and
  `ConditionalChannelDef` types connect to the deferred `condition`
  field on `ChannelDef` without modifying the existing definition.

### Dependencies

```
Events.Defs <- VegaLite.Datetime.Defs <- VegaLite.Defs
Events.Thms <- Events.Defs
Events.Trace.Defs <- Events.Defs
Events.Trace.Thms <- Events.Trace.Defs
Events.Tests <- Events.Trace.Defs
```

No circular dependencies.  No imports from outside the `Formats` region.

---

## 12. Remaining limitations

| Limitation | Detail |
| --- | --- |
| **No browser callback scheduler** | The trace evaluator is a pure function over finite event lists. It does not model `requestAnimationFrame`, microtask queues, or `setTimeout` delivery jitter. Debounce "delivery at deadline" is idealized: the event is placed at `t + window` exactly. |
| **Expression filters are opaque** | Filter expressions (`[event.shiftKey]`) are passed through as strings. The evaluator delegates to a caller-supplied `evalFilter` function; no expression parser or type-checker is included. |
| **Nanosecond clock is not a refinement** | The `.nanosecond` throttle clock is a distinct named policy, not a strict refinement of the `.millisecond` clock. It can admit events that the ms clock suppresses (demonstrated in test group 27). |
| **Init `-1` near epoch** | With `pause ≥ 1 ms`, the first event at `t = 0` is **suppressed** (gap = 1 ms, strict `> 1` is false). This matches Vega, where `Date.now()` returns large epoch-ms values in practice, so the init `-1` is unreachable. The formalization faithfully reproduces this quirk rather than special-casing it. |
| **Between inner bracket streams** | For bracket inner streams within a between construct (e.g., `[a, b] > [c, d]`), the inner bracket is parsed recursively; modifier hoisting applies only to single-selector inner streams. This is consistent with Vega's parser, which does not support modifiers on bracket inner streams in between position. |
| **No cross-construct ordering guarantee** | At equal timestamps, ordering is per-construct (handler registration order within a single between), not a universal guarantee across independent stream combinators. |

---

## References

- [Vega event streams](https://vega.github.io/vega/docs/event-streams/)
- [Vega signals](https://vega.github.io/vega/docs/signals/)
- [Vega-Lite selections](https://vega.github.io/vega-lite/docs/selection.html)
- [Vega-Lite parameters](https://vega.github.io/vega-lite/docs/parameter.html)
- [Vega-Lite conditions](https://vega.github.io/vega-lite/docs/condition.html)
- [`vega-event-selector` source](https://github.com/vega/vega/tree/main/packages/vega-event-selector)
- Core PR: [#9654](https://github.com/hiloopai/silmaril-lean/pull/9654)
  (`otto/vega-lite-core` -> `main`)
