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
sub-trace.  The evaluator is a pure function: no mutable state, no DOM,
no real-time clock.  Timing-dependent operators (throttle, debounce, timer)
use the timestamps in the trace.

## Datetime parametrization

Event timestamps use `DatetimeInterop.Nanoseconds` from the existing
datetime formalization.  This bridges naturally to the VL datetime system:
- Timer intervals specified in milliseconds convert via `* 1_000_000`
- Throttle/debounce windows compare nanosecond differences
- Pre-epoch events are supported (negative tick values)

## Separation: runtime inputs vs pure trace

The trace model is the **pure** layer.  It makes no assumptions about:
- How events enter the trace (host dispatch model)
- Event ordering guarantees beyond the trace's own ordering
- Side effects of `consume` (which is structural-only in the trace)

The **host effect** interpretation (§HostEffect) is a separate layer
that this module does not import.

## Embedding and projection

The module provides:
- `RawEvent → EventSelector → Bool`: membership test
- `EventStream → Trace → Trace`: stream evaluation
- Embedding: `SelectionDef ↪ SelectionDefExt` (adds default events)
- Forgetful projection: `SelectionDefExt → SelectionDef` (drops events)
- Agreement: `∀ ext, (ofSimple (toSimple ext)).toSimple = ext.toSimple`

## Equal-timestamp semantics

When two events share a timestamp, the trace preserves their input order.
This is consistent with the DOM event dispatch model (sequential within
a microtask) and the Vega runtime (which processes events in received order).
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
  -- Mark type filter
  (match sel.marktype with
   | none => true
   | some ty => decide (evt.markType = some ty)) &&
  -- Expression filters (all must pass)
  sel.filter.all (evalFilter · evt)

/-! ## Stream evaluation

Evaluate an event stream against a trace, producing the sub-trace of
events that the stream selects.

The evaluation is **single-pass**: it processes events in trace order,
maintaining state for between/gate and throttle/debounce.

### Between/gate semantics

`between(start, end) > stream` gates `stream` events:
- Initially **closed** (no events pass)
- Opens when `start` fires
- Closes when `end` fires
- Events from `stream` pass only while the gate is open
- The start event itself does **not** pass through (unless it also
  matches `stream`)
- The end event does **not** pass through

### Throttle/debounce semantics

**Throttle** (`{ms}`): after emitting an event, suppress subsequent
events for `ms` milliseconds (measured by trace timestamps).

**Debounce** (`{0, ms}`): delay emission until `ms` milliseconds of
quiet.  An event is emitted only if no subsequent event arrives within
the debounce window.  In trace semantics, this is computed by looking
ahead in the trace.

### Timer semantics

A timer stream with interval `ms` injects synthetic events at every
multiple of `ms` nanoseconds from the trace start.  Timer events have
`EventType.timer` and `EventSource.view`. -/

/-- The state tracked during between/gate evaluation. -/
inductive GateState where
  | closed
  | open
  deriving DecidableEq, Repr

variable {P : Type} in
/-- Evaluate a between/gate stream.  Returns the events from `inner`
that occur while the gate is open (between start and finish events). -/
def evalBetween
    (startStream finishStream innerStream : EventStream String)
    (trace : EventTrace P)
    (evalFilter : String → RawEvent P → Bool)
    (evalStreamFn : EventStream String → EventTrace P → (String → RawEvent P → Bool) → List (RawEvent P)) :
    List (RawEvent P) :=
  let startEvents := evalStreamFn startStream trace evalFilter
  let finishEvents := evalStreamFn finishStream trace evalFilter
  let innerEvents := evalStreamFn innerStream trace evalFilter
  -- Build a timeline of gate open/close transitions
  let opens := startEvents.map (·.timestamp.ticks)
  let closes := finishEvents.map (·.timestamp.ticks)
  -- For each inner event, check if it falls in an open interval
  innerEvents.filter fun evt =>
    let t := evt.timestamp.ticks
    -- Count opens before or at t, closes before or at t
    let nOpen := opens.filter (· ≤ t) |>.length
    let nClose := closes.filter (· ≤ t) |>.length
    -- Gate is open if more opens than closes
    nOpen > nClose

variable {P : Type} in
/-- Apply throttle to a list of events (already in time order).
Suppresses events that arrive within `windowNanos` of the last emitted event. -/
def applyThrottle (events : List (RawEvent P)) (windowNanos : Int) : List (RawEvent P) :=
  if windowNanos ≤ 0 then events
  else go events none []
where
  go : List (RawEvent P) → Option Int → List (RawEvent P) → List (RawEvent P)
  | [], _, acc => acc.reverse
  | evt :: rest, lastEmit, acc =>
    let t := evt.timestamp.ticks
    let emit := match lastEmit with
      | none => true
      | some last => t - last ≥ windowNanos
    if emit then go rest (some t) (evt :: acc)
    else go rest lastEmit acc

variable {P : Type} in
/-- Apply debounce to a list of events (already in time order).
An event is emitted only if no subsequent event arrives within
`windowNanos` of it. -/
def applyDebounce (events : List (RawEvent P)) (windowNanos : Int) : List (RawEvent P) :=
  if windowNanos ≤ 0 then events
  else go events []
where
  go : List (RawEvent P) → List (RawEvent P) → List (RawEvent P)
  | [], acc => acc.reverse
  | [evt], acc => (evt :: acc).reverse
  | evt :: next :: rest, acc =>
    let t := evt.timestamp.ticks
    let tNext := next.timestamp.ticks
    if tNext - t ≥ windowNanos then go (next :: rest) (evt :: acc)
    else go (next :: rest) acc

variable {P : Type} in
/-- Generate timer events within the time span of a trace.
Uses a fuel bound to ensure termination; the fuel is set to the
maximum number of timer events that can fit in the trace span. -/
def generateTimerEvents (trace : EventTrace P)
    (intervalMs : Nat) (mkPayload : Nanoseconds → P) : List (RawEvent P) :=
  if intervalMs == 0 then []
  else match trace.events.head?, trace.events.getLast? with
    | some first, some last =>
      let startTicks := first.timestamp.ticks
      let endTicks := last.timestamp.ticks
      let intervalNanos : Int := (intervalMs : Int) * 1000000
      if intervalNanos ≤ 0 then []
      else
        let maxEvents := ((endTicks - startTicks) / intervalNanos).toNat + 1
        go maxEvents intervalNanos startTicks mkPayload []
    | _, _ => []
where
  go : Nat → Int → Int → (Nanoseconds → P) → List (RawEvent P) → List (RawEvent P)
  | 0, _, _, _, acc => acc.reverse
  | fuel + 1, interval, current, mkPayload, acc =>
    let evt : RawEvent P := {
      timestamp := ⟨current⟩
      eventType := .timer
      source := .view
      payload := mkPayload ⟨current⟩
    }
    go fuel interval (current + interval) mkPayload (evt :: acc)

variable {P : Type} in
/-- Evaluate an event stream against a trace, producing the matching sub-trace.

The `evalFilter` parameter evaluates expression filters.  For the standard
Vega instantiation, this would evaluate Vega expression strings against
event properties.  For testing, a trivial `fun _ _ => true` accepts all. -/
def evalStream
    (stream : EventStream String)
    (trace : EventTrace P)
    (evalFilter : String → RawEvent P → Bool) : List (RawEvent P) :=
  match stream with
  | .selector sel =>
    let matched := trace.events.filter (fun evt => EventSelector.matches sel evt evalFilter)
    let throttled := applyThrottle matched sel.throttleParams.throttleNanos
    applyDebounce throttled sel.throttleParams.debounceNanos
  | .merge streams =>
    -- Merge all sub-streams, then sort by timestamp (stable sort preserves order)
    let all := streams.foldl (fun acc s => acc ++ evalStream s trace evalFilter) []
    -- Since individual streams preserve trace order and traces are ordered,
    -- the merge of ordered sub-sequences needs a merge sort.
    -- For simplicity, we just re-sort by timestamp (stable).
    all.mergeSort (fun a b => decide (a.timestamp.ticks ≤ b.timestamp.ticks))
  | .between start finish inner =>
    -- Evaluate sub-streams non-recursively through evalBetween helper
    let startEvts := evalStream start trace evalFilter
    let finishEvts := evalStream finish trace evalFilter
    let innerEvts := evalStream inner trace evalFilter
    let opens := startEvts.map (·.timestamp.ticks)
    let closes := finishEvts.map (·.timestamp.ticks)
    innerEvts.filter fun evt =>
      let t := evt.timestamp.ticks
      let nOpen := opens.filter (· ≤ t) |>.length
      let nClose := closes.filter (· ≤ t) |>.length
      nOpen > nClose
  | .filterStream inner filter =>
    (evalStream inner trace evalFilter).filter (evalFilter filter ·)
  | .throttleStream inner params =>
    let events := evalStream inner trace evalFilter
    applyDebounce (applyThrottle events params.throttleNanos) params.debounceNanos
  | .consumeStream inner =>
    -- In pure trace semantics, consume has no effect (it's a host-side directive)
    evalStream inner trace evalFilter
  | .signal _name =>
    -- Signal-driven streams require runtime state; in pure traces, they produce
    -- no events.  This is an explicit limitation documented below.
    []
  | .timerStream _intervalMs =>
    -- Timer streams require a payload constructor; without one, they produce
    -- no events in the generic evaluator.  Use `generateTimerEvents` directly
    -- for timer evaluation with a concrete payload.
    []
termination_by stream

/-! ## Selection state machine

A simple state machine for point and interval selections driven by
event traces.  This connects the event stream grammar to selection
conditions.

### Point selection state

A point selection maintains a **set of selected data point identifiers**.
Events add to or toggle membership.  The default event is `click`;
shift-click toggles.

### Interval selection state

An interval selection maintains a **bounding range** per projected
encoding channel.  The default events are `mousedown` (start drag),
`mousemove` (update during drag), `mouseup` (end drag).

This model captures the **declarative state machine** shape.  It does
not evaluate against actual data points (which requires the data layer). -/

/-- The state of a point selection: a set of selected point identifiers. -/
structure PointSelectionState where
  /-- Selected point identifiers (typically stringified data values). -/
  selected : List String := []
  deriving DecidableEq, Repr

/-- The state of an interval selection: ranges per channel. -/
structure IntervalRange where
  /-- Channel name (e.g., "x", "y"). -/
  channel : String
  /-- Range minimum (as a JSON-compatible number). -/
  lo : Int
  /-- Range maximum. -/
  hi : Int
  deriving DecidableEq, Repr

/-- The state of an interval selection. -/
structure IntervalSelectionState where
  /-- Active ranges per channel.  Empty means no selection active. -/
  ranges : List IntervalRange := []
  /-- Whether a drag is in progress. -/
  dragging : Bool := false
  deriving DecidableEq, Repr

/-- Unified selection state. -/
inductive SelectionState where
  | point (state : PointSelectionState)
  | interval (state : IntervalSelectionState)
  deriving DecidableEq, Repr

/-- Check whether a point selection is empty (no points selected). -/
def PointSelectionState.isEmpty (s : PointSelectionState) : Bool :=
  s.selected.isEmpty

/-- Check whether an interval selection is empty (no active ranges). -/
def IntervalSelectionState.isEmpty (s : IntervalSelectionState) : Bool :=
  s.ranges.isEmpty

/-- Check whether a selection state is empty. -/
def SelectionState.isEmpty : SelectionState → Bool
  | .point s => s.isEmpty
  | .interval s => s.isEmpty

/-- The initial (empty) state for a point selection. -/
def PointSelectionState.initial : PointSelectionState := {}

/-- The initial (empty) state for an interval selection. -/
def IntervalSelectionState.initial : IntervalSelectionState := {}

/-- Create the initial state for a selection type. -/
def SelectionState.initial : Silmaril.Formats.VegaLite.SelectionType → SelectionState
  | .point => .point .initial
  | .interval => .interval .initial

/-! ## Embedding and forgetful projection

The extended selection definition (`SelectionDefExt`) embeds the simple
model (`SelectionDef`) and projects back to it.  These form an
adjunction-like pair with a checked agreement property. -/

variable {F : Type} in
/-- The embedding–projection round trip preserves the simple model.
`toSimple ∘ ofSimple = id` on `SelectionDef`. -/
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
| Signal-driven stream evaluation | Structural only | Requires runtime dataflow graph; `evalStream` returns `[]` for `.signal` |
| Timer events in `evalStream` | Structural only | Requires payload constructor; use `generateTimerEvents` directly |
| Vega expression evaluation in filters | Opaque | Filter expressions are `String`; no expression parser |
| Data-aware selection membership | Not in this module | Requires the data layer (`VegaLite.Data`) |
| Nested view scope resolution | Not modeled | Requires the composition tree from `VegaLite.Defs.Spec` |
| Keyboard modifier state (ctrlKey, etc.) | In payload | Modeled as payload data, not first-class |
-/

end Silmaril.Formats.VegaLite.Events.Trace
