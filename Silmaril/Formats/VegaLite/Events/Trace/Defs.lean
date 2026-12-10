module

public import Silmaril.Formats.VegaLite.Events.Defs

/-! # Pure trace semantics for Vega event streams

Evaluation of event streams against ordered event traces, with no
host effects or real-time clock.

## Design

An **event trace** is a finite, time-ordered sequence of **timestamped raw
events**.  Each raw event carries:
- A timestamp (`DatetimeInterop.Nanoseconds`)
- An event type (`EventType`)
- An event source (`EventSource`)
- An optional mark name and mark type
- A payload (opaque `Payload` parameter, typically a JSON-like value map)

A **stream evaluator** takes a trace and produces a filtered, transformed
sub-trace with explicit delivery times.  The evaluator is a pure function:
no mutable state, no DOM, no real-time clock.  Timing-dependent operators
(throttle, debounce, timer) use the timestamps in the trace.

## Delivery time vs payload time

Each delivered event carries two timestamps:
- **Payload time** (`RawEvent.timestamp`): when the event occurred at the source
- **Delivery time** (`TimedEvent.deliveryTime`): when the event is delivered to
  downstream operators

For immediate operators (selector, filter, merge), delivery time equals payload
time.  For debounce, delivery time is the payload time plus the debounce window
(the event fires at the deadline).  Downstream throttle and gate operators use
delivery times for their timing decisions, not payload times.

## Throttle semantics (Vega v5.30.0)

Matches `packages/vega-dataflow/src/EventStream.js`:
- Comparison is **strict `>`**: `(deliveryTime - lastEmitTime) > pause`
- Initial `lastEmitTime` is `-1` (ensuring the first event always passes)
- Throttle does not delay events; it filters them in place

## Debounce semantics (explicit scheduler)

Replaces the look-ahead filter with an explicit scheduler model:
- Each event schedules a delivery at `deliveryTime + debounceWindow`
- If a new event arrives before the scheduled deadline, the pending
  delivery is cancelled and a new one is scheduled
- The final pending delivery fires at its deadline (finite horizon)
- Delivery time reflects the actual deadline, not the payload time

## Between/gate semantics (handler registration)

Gates use handler-registration order, matching Vega's runtime model:
- The start handler is registered before the end handler
- At equal timestamps, the start handler fires first (gate opens before close)
- An inner event passes only if the gate is open at its delivery time
- The gate starts closed

## Consume semantics

Consume produces explicit effect outputs (`ConsumeEffect`) indicating
that both `preventDefault` and `stopPropagation` should be invoked
**after** downstream receives the event (Vega v5.30.0).

## Datetime parametrization

Event timestamps use `DatetimeInterop.Nanoseconds` from the existing
datetime formalization.  This bridges naturally to the VL datetime system:
- Timer intervals specified in milliseconds convert via `* 1_000_000`
- Throttle/debounce windows compare nanosecond differences
- Pre-epoch events are supported (negative tick values)

## Pipeline order (Vega v5.30.0 stream.js)

The evaluation pipeline matches the construction order in
`packages/vega-runtime/src/stream.js`:

1. **Source matching** (`ctx.events(source, type, filter)`): type, source,
   mark, and expression filters applied at the source level
2. **Between** (`.between(start, end)`): gate inner events
3. **Filter** (`.filter(expr)`): redundant filter pass (defensive)
4. **Throttle** (`.throttle(pause)`): strict `>` rate limiting
5. **Debounce** (`.debounce(delay)`): trailing-edge, fires last event
6. **Consume** (`.consume(true)`): `preventDefault` + `stopPropagation`

The `.selector` evaluator performs only step 1.  Steps 2–6 are separate
`EventStream` combinators (`.between`, `.filterStream`, `.throttleStream`,
`.consumeStream`).  For standalone selectors parsed from string form,
`EventStream.parse` wraps active throttle params in `.throttleStream`.

## Equal-timestamp semantics

When two events share a timestamp, the trace preserves their input order.
This is consistent with the DOM event dispatch model (sequential within
a microtask) and the Vega runtime (which processes events in received order).
Tie ordering within a single `between` construct is explicit: the start
handler is registered before the end handler, so at the same delivery time
the start fires first.  This is **per-construct registration order**, not a
universal start-before-end guarantee across distinct source callbacks
(Vega v5.30.0 `EventStream.between`).

## Separation of concerns

Selection state machines (`SelectionState`, `PointSelectionState`,
`IntervalSelectionState`) are owned by a separate worker and are not
defined here.  This module provides the event delivery pipeline only.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Events.Trace

open Silmaril.Formats.VegaLite.Events
open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.DatetimeInterop

/-! ## Raw events -/

/-- A timestamped raw event in a trace.  The `Payload` parameter carries
event-specific data (mouse coordinates, key codes, etc.); the trace
semantics are parametric in this. -/
structure RawEvent (Payload : Type) where
  /-- UTC nanosecond timestamp of the event occurrence. -/
  timestamp : Nanoseconds
  /-- The DOM/Vega event type. -/
  eventType : EventType
  /-- The source that dispatched the event. -/
  source : EventSource
  /-- The name of the mark that the event targeted, if any. -/
  markName : Option String := none
  /-- The type of the mark that the event targeted, if any. -/
  markType : Option MarkType := none
  /-- Event-specific payload (coordinates, key, delta, etc.). -/
  payload : Payload
  deriving Repr

variable {P : Type} in
/-- Check whether a raw event was dispatched from a specific source. -/
def RawEvent.matchesSource (evt : RawEvent P) (src : EventSource) : Bool :=
  match src with
  | .view => decide (evt.source = .view)
  | .window => decide (evt.source = .window)
  | .scope name => decide (evt.source = .scope name)
  | .markName name => decide (evt.markName = some name)
  | .markType ty => decide (evt.markType = some ty)

variable {P : Type} in
/-- Whether a raw event originated from a DOM source (has a real DOM event
object with `preventDefault` / `stopPropagation`) under the Vega v5.30.0
event model.

Vega v5.30.0: timer events are synthetic `{timestamp, elapsed}` plain
objects — they have no DOM event interface.  `EventStream.receive` calls
`evt.preventDefault()` **without guard**; on synthetic objects this is a
TypeError at the host (separately caught/logged by configured host if
applicable).

This is a **convenience predicate** for classification, NOT the
evaluator's consume mechanism.  The evaluator uses
`EvalConfig.consumePolicy` (an explicit host predicate).
See `vegaConsumePolicy` for a named policy built on this predicate. -/
def RawEvent.isDOMSourced (evt : RawEvent P) : Bool :=
  match evt.eventType with
  | .timer => false
  | _ => true

/-! ## Consume capability

Classifies whether an event supports DOM consume operations
(`preventDefault`, `stopPropagation`).  Used as the return type of
`EvalConfig.consumePolicy`.

Vega v5.30.0 `EventStream.receive` calls `evt.preventDefault()` on the
**original DOM event** without checking whether the method exists.  For
synthetic events (timer: `{timestamp, elapsed}` plain object), this is a
TypeError — the method is undefined.  The host (browser error handler)
catches/logs this separately.

The model represents this faithfully: consume on a synthetic event
produces a `ConsumeEffect` with `.unsupported` capability, NOT a silent
skip.  The host decides what to do with unsupported effects. -/

/-- Whether a consumed event supports DOM consume operations.

- `supported`: the event has a real DOM interface; `preventDefault` and
  `stopPropagation` will execute normally at the host.
- `unsupported reason`: the event is synthetic — the host will TypeError
  when calling DOM methods.  The `reason` field documents why. -/
inductive ConsumeCapability where
  /-- Event supports DOM consume (preventDefault/stopPropagation exist). -/
  | supported
  /-- Event is synthetic — consume calls nonexistent methods (TypeError
  at host, separately caught/logged per host error policy). -/
  | unsupported (reason : String)
  deriving Repr

/-- Check whether a capability is `.supported`. -/
def ConsumeCapability.isSupported : ConsumeCapability → Bool
  | .supported => true
  | .unsupported _ => false

/-! ## Timed events

A `TimedEvent` pairs a raw event with a **delivery time**.  The delivery
time is when the event reaches downstream operators.  For immediate
operators this equals the payload time; for debounce it is delayed to
the deadline. -/

/-- A timed delivery: an event paired with its delivery time. -/
structure TimedEvent (Payload : Type) where
  /-- The original raw event. -/
  event : RawEvent Payload
  /-- When this event is delivered to downstream operators. -/
  deliveryTime : Nanoseconds
  deriving Repr

variable {P : Type} in
/-- Create an immediately-delivered timed event (delivery time = payload time). -/
def TimedEvent.immediate (evt : RawEvent P) : TimedEvent P :=
  ⟨evt, evt.timestamp⟩

/-! ## Consume effects -/

/-- A consume effect produced when a consumed stream delivers an event.
Both `preventDefault` and `stopPropagation` are invoked after the
downstream handler receives the event (Vega v5.30.0 semantics).

The `capability` field classifies whether the target event supports
these DOM operations.  Vega v5.30.0 `EventStream.receive` calls
`evt.preventDefault()` **without guard**: for synthetic events (timer)
this is a TypeError at the host, not a silent skip. -/
structure ConsumeEffect (Payload : Type) where
  /-- The event that triggered the consume. -/
  event : RawEvent Payload
  /-- Invoke `preventDefault`.  Always `true` per Vega consume. -/
  preventDefault : Bool := true
  /-- Invoke `stopPropagation`.  Always `true` per Vega consume. -/
  stopPropagation : Bool := true
  /-- Whether the target event actually supports consume operations.
  `.supported` for real DOM events; `.unsupported reason` for synthetic
  events where the host will TypeError.  Default `.supported` preserves
  backward compatibility with existing callers. -/
  capability : ConsumeCapability := .supported
  deriving Repr

/-! ## Stream output -/

/-- The output of evaluating an event stream: delivered events with their
delivery times and any side effects (consume).

Downstream operators inspect `deliveries` and use each event's
`deliveryTime` for timing decisions.  `consumeEffects` are collected
through the pipeline and represent host-side effects to be performed
after each event is received. -/
structure StreamOutput (Payload : Type) where
  /-- Delivered events with their delivery times, in delivery-time order. -/
  deliveries : List (TimedEvent Payload)
  /-- Consume effects produced after delivery. -/
  consumeEffects : List (ConsumeEffect Payload) := []
  deriving Repr

variable {P : Type} in
/-- Extract the raw events from a stream output. -/
def StreamOutput.events (out : StreamOutput P) : List (RawEvent P) :=
  out.deliveries.map (·.event)

variable {P : Type} in
/-- The number of delivered events. -/
def StreamOutput.length (out : StreamOutput P) : Nat :=
  out.deliveries.length

/-- An empty stream output with no deliveries or effects. -/
def StreamOutput.empty (P : Type) : StreamOutput P := ⟨[], []⟩

/-! ## Event traces -/

/-- An event trace: a finite, time-ordered sequence of timestamped events.
The ordering invariant is enforced by `Trace.isOrdered`. -/
structure EventTrace (Payload : Type) where
  /-- The events in time order. -/
  events : List (RawEvent Payload)
  deriving Repr

variable {P : Type} in
/-- Check whether a trace is time-ordered (non-strictly: equal timestamps
are permitted, preserving input order). -/
def EventTrace.isOrdered (trace : EventTrace P) : Bool :=
  go trace.events
where
  go : List (RawEvent P) → Bool
  | [] => true
  | [_] => true
  | e₁ :: e₂ :: rest => decide (e₁.timestamp.ticks ≤ e₂.timestamp.ticks) && go (e₂ :: rest)

/-- The empty trace. -/
def EventTrace.empty (P : Type) : EventTrace P := ⟨[]⟩

variable {P : Type} in
/-- Number of events in the trace. -/
def EventTrace.length (trace : EventTrace P) : Nat := trace.events.length

variable {P : Type} in
/-- Append a single event to the trace. -/
def EventTrace.snoc (trace : EventTrace P) (evt : RawEvent P) : EventTrace P :=
  ⟨trace.events ++ [evt]⟩

variable {P : Type} in
/-- Concatenate two traces (caller ensures combined ordering). -/
def EventTrace.append (t₁ t₂ : EventTrace P) : EventTrace P :=
  ⟨t₁.events ++ t₂.events⟩

/-! ## Selector matching

Test whether a raw event matches an event selector.  This is the core
membership predicate for the trace semantics.

Filter expressions are evaluated by an external `evalFilter` function
supplied by the caller.  The trace model does not interpret expressions. -/

variable {P : Type} in
/-- Check whether a raw event matches an event selector.
The `evalFilter` function evaluates expression filters against the event. -/
def EventSelector.matches
    (sel : EventSelector String)
    (evt : RawEvent P)
    (evalFilter : String → RawEvent P → Bool) : Bool :=
  -- Type match
  decide (evt.eventType = sel.eventType) &&
  -- Source match (none = default = match all from view or appropriate default)
  (match sel.source with
   | none => true
   | some src => evt.matchesSource src) &&
  -- Mark name filter
  (match sel.markname with
   | none => true
   | some name => decide (evt.markName = some name)) &&
  -- Mark type filter: wildcard `*` matches any mark but NOT no-mark
  -- background (Vega v5.30.0 `DEFAULT_MARKS` semantics: `*:click`
  -- requires the event to come from some mark, not the view background).
  (match sel.marktype with
   | none => true
   | some .any => evt.markType.isSome
   | some ty => decide (evt.markType = some ty)) &&
  -- Expression filters (all must pass)
  sel.filter.all (evalFilter · evt)

/-! ## Stream evaluation

Evaluate an event stream against a trace, producing delivered events
with their delivery times and any consume effects.

### Between/gate semantics (handler registration)

`between(start, end) > stream` gates `stream` events:
- Initially **closed** (no events pass)
- Opens when `start` fires; closes when `end` fires
- At the same delivery time within this construct, start handlers fire
  before end handlers (registration order: start is registered first).
  This is **per-construct ordering**, not a universal start-before-end
  guarantee across distinct source callbacks (Vega v5.30.0).
- Events from `stream` pass only while the gate is open
- The start/end events themselves do **not** pass through (unless they
  also match `stream`)

### Throttle semantics (Vega v5.30.0)

`{ms}`: **strict `>`** comparison with **init `-1`**.  After emitting,
suppress events until `deliveryTime - lastEmitTime > ms`.  The initial
`lastEmitTime = -1` ensures the first event always passes regardless of
its timestamp.

### Debounce semantics (explicit scheduler)

`{0, ms}`: each event schedules delivery at `deliveryTime + ms`.  If a
new event arrives before the deadline, the pending timer is cancelled
and rescheduled.  The last event in a burst fires at its deadline
(finite horizon).  Delivery time reflects the deadline. -/

/-- The state tracked during between/gate evaluation. -/
inductive GateState where
  | closed
  | open
  deriving DecidableEq, Repr

/-- Policy for the final pending event in a debounce window.

- `flushAll`: the last pending event always delivers at its deadline
  (default; matches Vega v5.30.0 `vega-util/debounce.js` where
  `setTimeout` fires before the trace ends)
- `noFlush`: pending events at trace end are discarded (models a strict
  online stream that never reaches a quiescent state) -/
inductive DebouncePolicy where
  /-- Last pending event delivers at deadline (Vega default). -/
  | flushAll
  /-- Pending events at trace end are discarded. -/
  | noFlush
  deriving DecidableEq, Repr

/-- Clock model for throttle comparison precision.

Vega's `EventStream.js` throttle uses `Date.now()` which returns
**integer milliseconds**.  The init value `t0 = -1` and the pause
parameter are both in the same millisecond unit.  The comparison
`(Date.now() - t0) > pause` operates entirely in ms space.

- `millisecond` (**default, Vega-faithful**): quantizes delivery-time
  ticks to whole milliseconds (integer division by 1 000 000) before
  comparison.  Window is also converted to ms.  Init = −1 (ms).
  Exactly reproduces Vega v5.30.0 throttle pass/suppress decisions
  for any timestamp from `Date.now()`.

- `nanosecond` (simpler model): compares raw nanosecond ticks without
  quantization.  Window stays in ns.  Init = −1 (ns).

**When the two modes agree.**  When every delivery-time tick is an exact
multiple of 1 000 000 (i.e., timestamps were constructed from whole
milliseconds), ms and ns modes produce identical pass/suppress decisions.
This holds because `(a*k - b*k) > w*k ↔ (a - b) > w` for `k > 0`.

**When they diverge.**  Two events at 1001.000001 ms and 1000 ms with
pause = 1 ms: ns mode passes the second event (gap 1 000 001 ns > 1 000 000),
ms mode suppresses it (gap 1 ms, `1 > 1` is false under strict `>`).
The divergence is observable only at sub-millisecond timestamp differences
near exact ms boundaries. -/
inductive ThrottleClock where
  /-- Quantize to ms before comparison (Vega-faithful).  Default. -/
  | millisecond
  /-- Compare raw nanosecond ticks (simpler, finer-grained). -/
  | nanosecond
  deriving DecidableEq, Repr

/-- Quantize a nanosecond tick value to clock units.
Millisecond mode divides by 1 000 000 (integer truncation toward zero).
Nanosecond mode is the identity. -/
def ThrottleClock.quantize : ThrottleClock → Int → Int
  | .millisecond, ns => ns / 1000000
  | .nanosecond,  ns => ns

variable {P : Type} in
/-- Apply throttle to timed events.

Matches Vega v5.30.0 `EventStream.js`: strict `(t - last) > pause`
comparison with initial `lastEmitTime = -1`, using delivery times.

The `clock` parameter controls comparison precision:
- `.millisecond` (default): quantizes delivery times and window to ms
  before comparison.  Init = −1 ms.  Exactly reproduces `Date.now()`
  behavior.
- `.nanosecond`: compares raw ns ticks.  Init = −1 ns.  Agrees with
  ms mode when all timestamps are ms-aligned; diverges at sub-ms
  boundaries.

**Explicit zero.**  With `windowNanos = 0`, the strict `> 0` comparison
suppresses same-clock-unit events after the first.

Negative windows are the identity (operator is effectively absent). -/
def applyThrottle (events : List (TimedEvent P)) (windowNanos : Int)
    (clock : ThrottleClock := .millisecond) : List (TimedEvent P) :=
  if windowNanos < 0 then events
  else
    let windowClock := clock.quantize windowNanos
    go windowClock events (-1 : Int) []
where
  go (windowClock : Int) : List (TimedEvent P) → Int → List (TimedEvent P) → List (TimedEvent P)
  | [], _, acc => acc.reverse
  | te :: rest, lastEmit, acc =>
    -- Quantize delivery time to clock units
    let t := clock.quantize te.deliveryTime.ticks
    -- Strict > matching Vega's (Date.now() - t0) > pause
    if t - lastEmit > windowClock then go windowClock rest t (te :: acc)
    else go windowClock rest lastEmit acc

variable {P : Type} in
/-- Apply debounce with explicit scheduler semantics.

Each event schedules a delivery at `deliveryTime + windowNanos`.
If a new event arrives (by delivery time) before the scheduled deadline,
the pending delivery is cancelled and a new one is scheduled.  The
`policy` parameter controls the final pending event:

- `flushAll` (default): the last pending event delivers at its deadline
  (finite horizon; matches Vega's `setTimeout` semantics)
- `noFlush`: pending events at trace end are discarded

**Explicit zero.**  With `windowNanos = 0`, the debounce operator IS
in the pipeline: each event schedules delivery at `deliveryTime + 0`
(a scheduled callback at delay 0).  Successive events at the same
delivery time cancel each other; only the last event in a burst with
a gap of `> 0` to the next delivers.

Negative windows are the identity (operator is effectively absent).

The delivered events have their delivery times set to the debounce
deadline, so downstream operators see the delayed delivery. -/
def applyDebounce (events : List (TimedEvent P)) (windowNanos : Int)
    (policy : DebouncePolicy := .flushAll) : List (TimedEvent P) :=
  if windowNanos < 0 then events
  else go events []
where
  go : List (TimedEvent P) → List (TimedEvent P) → List (TimedEvent P)
  | [], acc => acc.reverse
  | [te], acc =>
    -- Last event: apply policy
    match policy with
    | .flushAll =>
      let deadline := te.deliveryTime.ticks + windowNanos
      (⟨te.event, ⟨deadline⟩⟩ :: acc).reverse
    | .noFlush => acc.reverse
  | te :: next :: rest, acc =>
    let deadline := te.deliveryTime.ticks + windowNanos
    -- Next event arrives strictly after deadline → timer fires, deliver
    if next.deliveryTime.ticks > deadline then
      go (next :: rest) (⟨te.event, ⟨deadline⟩⟩ :: acc)
    else
      -- Next event cancels the pending timer (arrives at or before deadline)
      go (next :: rest) acc

variable {P : Type} in
/-- Generate deterministic timer events within the time span of a trace,
with both timestamp and elapsed time passed to the payload constructor.

This is a **named test helper** for constructing timer event lists
from a trace span and interval.  The evaluator does NOT call this
internally; it uses `EvalConfig.timerEvents` (explicit host-provided
deliveries).  Callers compose this helper into their config:

    { timerEvents := fun interval => generateTimerEventsWithElapsed trace interval mk }

The callback receives `(timestamp, elapsed)` matching Vega v5.30.0's
timer callback signature `{timestamp: Date.now(), elapsed: now - start}`.

**Assumptions:**
- **Interval identity:** `intervalMs > 0` produces events at exact multiples
  of the interval from the trace start.  Actual host timers may drift.
- **Nondecreasing host timestamps:** generated timestamps are monotonically
  nondecreasing (since `intervalNanos > 0`).  Real `Date.now()` is assumed
  nondecreasing but host clock adjustments are not modeled.

Uses a fuel bound to ensure termination; the fuel is set to the
maximum number of timer events that can fit in the trace span. -/
def generateTimerEventsWithElapsed (trace : EventTrace P)
    (intervalMs : Nat) (mkPayload : Nanoseconds → Nanoseconds → P) : List (RawEvent P) :=
  if intervalMs == 0 then []
  else match trace.events.head?, trace.events.getLast? with
    | some first, some last =>
      let startTicks := first.timestamp.ticks
      let endTicks := last.timestamp.ticks
      let intervalNanos : Int := (intervalMs : Int) * 1000000
      if intervalNanos ≤ 0 then []
      else
        let maxEvents := ((endTicks - startTicks) / intervalNanos).toNat + 1
        go maxEvents intervalNanos startTicks startTicks mkPayload []
    | _, _ => []
where
  go : Nat → Int → Int → Int → (Nanoseconds → Nanoseconds → P) → List (RawEvent P) → List (RawEvent P)
  | 0, _, _, _, _, acc => acc.reverse
  | fuel + 1, interval, start, current, mkPayload, acc =>
    let evt : RawEvent P := {
      timestamp := ⟨current⟩
      eventType := .timer
      source := .view
      payload := mkPayload ⟨current⟩ ⟨current - start⟩
    }
    go fuel interval start (current + interval) mkPayload (evt :: acc)

variable {P : Type} in
/-- Legacy-compatible unary timer event generator: wraps
`generateTimerEventsWithElapsed` with a callback that ignores elapsed time.
Preserves the original `Nanoseconds → P` signature. -/
def generateTimerEvents (trace : EventTrace P)
    (intervalMs : Nat) (mkPayload : Nanoseconds → P) : List (RawEvent P) :=
  generateTimerEventsWithElapsed trace intervalMs (fun ts _ => mkPayload ts)

/-! ## Stream evaluator configuration

The evaluator is parameterized by `EvalConfig`, which provides:
1. **Timer event source:** explicit host-provided timer deliveries keyed
   by interval.  Default: no events (structural only).
   `generateTimerEventsWithElapsed` is a **named test helper** for
   constructing timer events from a trace span — NOT the default schedule.
   `generateTimerEvents` wraps it with a unary callback (legacy API).
2. **Consume policy:** an explicit host predicate that classifies each
   event's consume capability.  Default: all events `.supported`
   (assumes DOM-sourced events where `preventDefault()` is available).
   The opt-in `vegaConsumePolicy` distinguishes timer events (synthetic,
   `preventDefault` undefined) from DOM events; it does not replay host
   errors or guarantee execution order.

`evalStream` is a specialization of `evalStreamWith` with the legacy
configuration (no timer events, all-supported consume).  There is one
evaluator body; `evalStream` delegates to it.

**Agreement property:** `evalStreamWith (.legacy P)` = `evalStream`
definitionally (see `Thms.evalStreamWith_eq_evalStream`). -/

/-- Configuration for the stream evaluator.

**Timer events:** `timerEvents intervalMs` returns the host-provided
timer event list for a given interval.  The evaluator does not generate
events itself — that is a host/test concern.  Use
`generateTimerEventsWithElapsed` (or the unary `generateTimerEvents`)
as named helpers to construct events from a trace span.

**Consume policy:** `consumePolicy evt` classifies whether an event
supports DOM consume operations.  The evaluator always produces
`ConsumeEffect` for consumed events; the `capability` field on each
effect carries the classification.  The default policy (all `.supported`)
assumes DOM-sourced events.  For mixed traces with synthetic events
(timers), use `vegaConsumePolicy` or a custom predicate. -/
structure EvalConfig (P : Type) where
  /-- Host-provided timer event source, keyed by interval in ms.
  Default: no events (structural only). -/
  timerEvents : Nat → List (RawEvent P) := fun _ => []
  /-- Consume capability policy.  Classifies each event for the
  `ConsumeEffect.capability` field.  Default: all `.supported`
  (assumes DOM-sourced events where `preventDefault` is available;
  use `vegaConsumePolicy` for traces with synthetic timer events). -/
  consumePolicy : RawEvent P → ConsumeCapability := fun _ => .supported

/-- Legacy configuration: no timer events, all-supported consume.
`evalStreamWith (.legacy P) = evalStream` definitionally. -/
def EvalConfig.legacy (P : Type) : EvalConfig P := {}

variable {P : Type} in
/-- Vega v5.30.0 consume policy: timer events are synthetic
`{timestamp, elapsed}` plain objects — `preventDefault` /
`stopPropagation` is undefined.  `EventStream.receive` calls without
guard → TypeError at the host.

This is an **opt-in named policy**, not the default.  It uses
`RawEvent.isDOMSourced` as the classification predicate.  Callers
who know their event source is entirely DOM-based can use the
default (all supported).  Callers with synthetic event sources
opt into this or provide a custom policy. -/
def vegaConsumePolicy (evt : RawEvent P) : ConsumeCapability :=
  if evt.isDOMSourced then .supported
  else .unsupported "synthetic event: preventDefault/stopPropagation undefined (Vega v5.30.0 timer)"

variable {P : Type} in
/-- Evaluate an event stream against a trace, producing delivered events
with their delivery times and any consume effects.

This is the **single evaluator body**.  `evalStream` delegates to this
with `EvalConfig.legacy`.

The `evalFilter` parameter evaluates expression filters.  For the standard
Vega instantiation, this would evaluate Vega expression strings against
event properties.  For testing, a trivial `fun _ _ => true` accepts all.

**Timer streams** (`.timerStream intervalMs`): uses `config.timerEvents
intervalMs` to obtain the host-provided events.  With legacy config
(default), returns empty.

**Consume** (`.consumeStream`): produces `ConsumeEffect` for **every**
delivered event (matching Vega v5.30.0 `EventStream.receive` which calls
without guard).  The `capability` field is set by `config.consumePolicy`.
With legacy config, all effects have `.supported`.  With
`vegaConsumePolicy`, timer events get `.unsupported`. -/
def evalStreamWith
    (config : EvalConfig P)
    (stream : EventStream String)
    (trace : EventTrace P)
    (evalFilter : String → RawEvent P → Bool) : StreamOutput P :=
  match stream with
  | .selector sel =>
    -- Source-level matching only: type, source, mark, expression filters.
    -- Throttle/debounce are NOT applied here — they belong in the pipeline
    -- (via .throttleStream), matching Vega v5.30.0 stream.js order:
    --   source(filter) → between → filter → throttle → debounce → consume
    let matched := trace.events.filter (fun evt => EventSelector.matches sel evt evalFilter)
    let timed := matched.map TimedEvent.immediate
    ⟨timed, []⟩
  | .merge streams =>
    let outputs := streams.map (fun s => evalStreamWith config s trace evalFilter)
    let allDeliveries := outputs.foldl (fun acc o => acc ++ o.deliveries) []
    let allEffects := outputs.foldl (fun acc o => acc ++ o.consumeEffects) []
    -- Merge-sort by delivery time (stable: preserves input order at ties)
    let sorted := allDeliveries.mergeSort (fun a b =>
      decide (a.deliveryTime.ticks ≤ b.deliveryTime.ticks))
    ⟨sorted, allEffects⟩
  | .between start finish inner =>
    let startOut := evalStreamWith config start trace evalFilter
    let finishOut := evalStreamWith config finish trace evalFilter
    let innerOut := evalStreamWith config inner trace evalFilter
    -- Build gate transitions with registration-order tie-breaking:
    -- opens (tagged true) sort before closes (tagged false) at same time
    let opens := startOut.deliveries.map (fun te => (te.deliveryTime.ticks, true))
    let closes := finishOut.deliveries.map (fun te => (te.deliveryTime.ticks, false))
    let transitions := (opens ++ closes).mergeSort (fun a b =>
      if a.1 < b.1 then true
      else if a.1 > b.1 then false
      else -- Same time: opens (true) sort before closes (false)
        decide (a.2 = true && b.2 = false) ||
        decide (a.2 = true && b.2 = true) ||
        decide (a.2 = false && b.2 = false))
    -- For each inner event, check gate state at its delivery time
    let filtered := innerOut.deliveries.filter fun te =>
      let t := te.deliveryTime.ticks
      let relevant := transitions.filter (fun (time, _) => time ≤ t)
      match relevant.getLast? with
      | none => false  -- Initially closed
      | some (_, isOpen) => isOpen
    -- Consume effects: start/end effects propagate unconditionally.
    -- Inner consume effects propagate for ALL inner events, NOT just gated
    -- ones.  For Vega-faithful behavior, place .consumeStream OUTSIDE
    -- .between (which the parser does automatically).  If .consumeStream
    -- is manually placed inside .between, effects leak for suppressed events.
    let allEffects := startOut.consumeEffects ++ finishOut.consumeEffects ++
      innerOut.consumeEffects
    ⟨filtered, allEffects⟩
  | .filterStream inner filter =>
    let out := evalStreamWith config inner trace evalFilter
    let filtered := out.deliveries.filter (fun te => evalFilter filter te.event)
    ⟨filtered, out.consumeEffects⟩
  | .throttleStream inner params =>
    let out := evalStreamWith config inner trace evalFilter
    -- Vega-faithful: ms-quantized throttle (Date.now() precision)
    let throttled := match params.throttleNanos with
      | some w => applyThrottle out.deliveries w .millisecond
      | none => out.deliveries
    let debounced := match params.debounceNanos with
      | some w => applyDebounce throttled w
      | none => throttled
    ⟨debounced, out.consumeEffects⟩
  | .consumeStream inner =>
    let out := evalStreamWith config inner trace evalFilter
    -- Produce ConsumeEffect for EVERY delivered event (Vega v5.30.0
    -- parity: EventStream.receive calls evt.preventDefault() without
    -- guard).  The capability field classifies whether the host will
    -- succeed or TypeError on each event.
    let effects := out.deliveries.map (fun te =>
      { event := te.event, capability := config.consumePolicy te.event : ConsumeEffect P })
    ⟨out.deliveries, out.consumeEffects ++ effects⟩
  | .signal _name =>
    -- Signal-driven streams require runtime state; in pure traces, they
    -- produce no events.  This is an explicit limitation.
    StreamOutput.empty P
  | .timerStream intervalMs =>
    -- Timer events come from explicit host-provided deliveries.
    -- With legacy config, timerEvents returns [] (empty, same as before).
    let events := config.timerEvents intervalMs
    let timed := events.map TimedEvent.immediate
    ⟨timed, []⟩
termination_by stream

variable {P : Type} in
/-- Evaluate an event stream with legacy configuration.

This is a specialization of `evalStreamWith` with `EvalConfig.legacy`:
no timer events, all-supported consume.  There is **no body
duplication** — this delegates to the shared core.

**Agreement:** `evalStream s t f = evalStreamWith (.legacy P) s t f`
by definition. -/
def evalStream
    (stream : EventStream String)
    (trace : EventTrace P)
    (evalFilter : String → RawEvent P → Bool) : StreamOutput P :=
  evalStreamWith (.legacy P) stream trace evalFilter

/-! ## Embedding and forgetful projection

The extended selection definition (`SelectionDefExt`) embeds the simple
model (`SelectionDef`) and projects back to it.  These form an
adjunction-like pair with a checked agreement property. -/

variable {F : Type} in
/-- The embedding-projection round trip preserves the simple model.
`toSimple . ofSimple = id` on `SelectionDef`. -/
theorem SelectionDefExt.roundtrip_simple (simple : Silmaril.Formats.VegaLite.SelectionDef F) :
    (SelectionDefExt.ofSimple simple).toSimple = simple := by
  simp [SelectionDefExt.ofSimple, SelectionDefExt.toSimple]

/-! ## Host effect interpretation layer

This section **declares** the interface for host effects without
providing an implementation.  The pure trace model above evaluates
streams without side effects; the host effect layer wraps it with:

- `consume`: calls `event.preventDefault()` and `event.stopPropagation()`
- Timer scheduling: creates real-time intervals
- Signal updates: propagates signal values through the dataflow graph
- DOM event dispatch: connects browser events to the trace

The host effect layer is a **separate concern** that the trace model
does not depend on.  It is declared here as a structure for downstream
consumers to implement.

**Why structure, not class.** A structure allows multiple interpretations
(test harness, browser runtime, server-side evaluation) without global
instance coherence. -/

/-- The host effect interface.  Downstream consumers implement this to
connect the pure trace model to a specific runtime. -/
structure HostEffect (Payload M : Type) where
  /-- Consume an event (prevent default, stop propagation). -/
  consume : RawEvent Payload → M
  /-- Schedule a timer with the given interval in milliseconds. -/
  scheduleTimer : Nat → (Nanoseconds → Payload) → M
  /-- Update a signal value. -/
  updateSignal : SignalRef → Payload → M
  /-- Read the current value of a signal. -/
  readSignal : SignalRef → M

/-! ## Explicit limitations

| Feature | Status | Reason |
| --- | --- | --- |
| Signal-driven stream evaluation | Structural only | Requires runtime dataflow graph; both evaluators return empty for `.signal` |
| Timer events in `evalStream` | Structural only | Legacy config: `timerEvents` returns `[]`.  Use `evalStreamWith` with explicit host deliveries |
| Timer events in `evalStreamWith` | **Host-provided** | Explicit `timerEvents` keyed by interval; `generateTimerEventsWithElapsed`/`generateTimerEvents` as named test helpers |
| Consume on synthetic events | **Typed** | `ConsumeEffect.capability` classifies supported vs unsupported; `vegaConsumePolicy` opt-in |
| Vega expression evaluation in filters | Opaque | Filter expressions are `String`; no expression parser |
| Data-aware selection membership | Not in this module | Requires the data layer (`VegaLite.Data`) |
| Nested view scope resolution | Not modeled | Requires the composition tree from `VegaLite.Defs.Spec` |
| Keyboard modifier state (ctrlKey, etc.) | In payload | Modeled as payload data, not first-class |
| Selection state machine | Separate worker | `SelectionState` is owned by another worker; not duplicated here |
-/

end Silmaril.Formats.VegaLite.Events.Trace
