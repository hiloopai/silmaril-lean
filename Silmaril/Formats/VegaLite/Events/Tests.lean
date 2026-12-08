module

import Silmaril.Formats.VegaLite.Events.Trace.Defs
meta import Silmaril.Formats.VegaLite.Events.Defs
meta import Silmaril.Formats.VegaLite.Events.Trace.Defs

/-! # Vega event stream worked trace tests

Executable tests for the pure trace semantics, exercising:
1. Event type string round-trips
2. Selector matching against raw events
3. Stream evaluation (filter, merge, between/gate, throttle, debounce)
4. Timer event generation
5. Embedding/projection round-trips
6. Equal-timestamp ordering
7. Gate state transitions (handler-registration order)
8. Throttle strict `>` with init `-1` semantics (Vega v5.30.0)
9. Debounce explicit scheduler with delivery at deadline (finite horizon)
10. Consume effect generation (preventDefault + stopPropagation)
11. Selector string parser with typed errors

Each test constructs concrete traces and evaluates streams against them,
verifying the expected output.

## Proof discipline

Tests that involve only inductive matching and structure field access
use `example ... := rfl` (kernel-verified).  Tests that involve:
- `evalStream` (well-founded recursion, not kernel-reducible)
- `EventSelector.print` with numeric `toString` (`Nat.repr` is `@[extern]`)
- `generateTimerEventsWithElapsed`/`generateTimerEvents` (fuel-based iteration)
- `EventStream.parse` (string processing)

use `#guard` (interpreter-verified at elaboration time).

## Payload model

Tests use `Unit` as the event payload (no event-specific data needed
for the structural tests).  Production use would carry mouse coordinates,
key codes, etc.

## Datetime bridge

Timestamps use `DatetimeInterop.Nanoseconds`.  Test values are constructed
as epoch milliseconds x 1_000_000 for readability.
-/

namespace Silmaril.Formats.VegaLite.Events.Tests

open Silmaril.Formats.VegaLite.Events
open Silmaril.Formats.VegaLite.Events.Trace
open Silmaril.Formats.DatetimeInterop

/-! ## Helper constructors -/

/-- Construct a nanosecond timestamp from epoch milliseconds. -/
def msToNanos (ms : Int) : Nanoseconds := ⟨ms * 1000000⟩

/-- Construct a raw event with the given type, source, and timestamp (ms). -/
def mkEvent (ty : EventType) (src : EventSource) (ms : Int) : RawEvent Unit :=
  { timestamp := msToNanos ms, eventType := ty, source := src, payload := () }

/-- Construct a click event on the view at the given timestamp (ms). -/
def mkClick (ms : Int) : RawEvent Unit :=
  mkEvent (.pointer .click) .view ms

/-- Construct a mousemove event on the view at the given timestamp (ms). -/
def mkMousemove (ms : Int) : RawEvent Unit :=
  mkEvent (.pointer .mousemove) .view ms

/-- Construct a mousedown event on the view at the given timestamp (ms). -/
def mkMousedown (ms : Int) : RawEvent Unit :=
  mkEvent (.pointer .mousedown) .view ms

/-- Construct a mouseup event on the view at the given timestamp (ms). -/
def mkMouseup (ms : Int) : RawEvent Unit :=
  mkEvent (.pointer .mouseup) .view ms

/-- Construct a keydown event from the window at the given timestamp (ms). -/
def mkKeydown (ms : Int) : RawEvent Unit :=
  mkEvent (.keyboard .keydown) .window ms

/-- Construct a click event with a specific nanosecond timestamp. -/
def mkClickNs (ns : Nanoseconds) : RawEvent Unit :=
  { timestamp := ns, eventType := .pointer .click, source := .view, payload := () }

/-- A trivial filter evaluator that accepts all events. -/
def trivialFilter : String → RawEvent Unit → Bool := fun _ _ => true

/-- Construct a timed event with immediate delivery (ms). -/
def mkTimed (evt : RawEvent Unit) : TimedEvent Unit :=
  TimedEvent.immediate evt

/-! ## 1. Event type string round-trips -/

/-- All pointer event types round-trip through string encoding. -/
example : PointerEventType.ofEventString? "click" = some .click := rfl
example : PointerEventType.ofEventString? "mousedown" = some .mousedown := rfl
example : PointerEventType.ofEventString? "mousemove" = some .mousemove := rfl
example : PointerEventType.ofEventString? "pointerdown" = some .pointerdown := rfl

/-- Keyboard event types round-trip. -/
example : KeyboardEventType.ofEventString? "keydown" = some .keydown := rfl
example : KeyboardEventType.ofEventString? "keyup" = some .keyup := rfl

/-- Touch event types round-trip. -/
example : TouchEventType.ofEventString? "touchstart" = some .touchstart := rfl

/-- Invalid strings return none. -/
example : PointerEventType.ofEventString? "invalid" = none := rfl
example : EventType.ofEventString? "nonexistent" = none := rfl

/-- Unified event type parsing. -/
example : EventType.ofEventString? "click" = some (.pointer .click) := rfl
example : EventType.ofEventString? "keydown" = some (.keyboard .keydown) := rfl
example : EventType.ofEventString? "wheel" = some .wheel := rfl
example : EventType.ofEventString? "timer" = some .timer := rfl
example : EventType.ofEventString? "resize" = some .resize := rfl

/-! ## 2. Selector matching -/

/-- A click selector matches a click event from the view. -/
example : EventSelector.matches
    ({ eventType := .pointer .click : EventSelector String })
    (mkClick 100) trivialFilter = true := rfl

/-- A click selector does not match a mousedown event. -/
example : EventSelector.matches
    ({ eventType := .pointer .click : EventSelector String })
    (mkMousedown 100) trivialFilter = false := rfl

/-- A window-sourced selector matches window events. -/
example :
    EventSelector.matches
    ({ eventType := .keyboard .keydown, source := some .window : EventSelector String })
    (mkKeydown 100) trivialFilter = true := rfl

/-- A window-sourced selector does not match view events. -/
example :
    EventSelector.matches
    ({ eventType := .keyboard .keydown, source := some .window : EventSelector String })
    (mkEvent (.keyboard .keydown) .view 100) trivialFilter = false := rfl

/-- Mark name filtering works. -/
example :
    let sel : EventSelector String := { eventType := .pointer .click, markname := some "points" }
    let evt : RawEvent Unit := {
      timestamp := msToNanos 100, eventType := .pointer .click,
      source := .view, markName := some "points", payload := ()
    }
    EventSelector.matches sel evt trivialFilter = true := rfl

/-- Mark name mismatch. -/
example :
    let sel : EventSelector String := { eventType := .pointer .click, markname := some "points" }
    let evt : RawEvent Unit := {
      timestamp := msToNanos 100, eventType := .pointer .click,
      source := .view, markName := some "lines", payload := ()
    }
    EventSelector.matches sel evt trivialFilter = false := rfl

/-! ## 3. Stream evaluation: basic selector

Stream evaluation uses `evalStream` which is defined with well-founded
recursion (`termination_by`), so the kernel cannot reduce it for `rfl`
proofs.  These tests use `#guard` (interpreter evaluation). -/

-- A click stream over a trace with mixed events selects only clicks.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 100, mkMousemove 200, mkClick 300, mkMousedown 400]⟩
    let stream : EventStream String := .selector { eventType := .pointer .click }
    (evalStream stream trace trivialFilter).length == 2

-- An empty trace yields an empty result.
#guard
    let stream : EventStream String := .selector { eventType := .pointer .click }
    (evalStream stream (EventTrace.empty Unit) trivialFilter).length == 0

/-! ## 4. Stream evaluation: merge -/

-- Merging click and mousedown streams selects both event types.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 100, mkMousemove 200, mkMousedown 300, mkClick 400]⟩
    let clickStream : EventStream String := .selector { eventType := .pointer .click }
    let downStream : EventStream String := .selector { eventType := .pointer .mousedown }
    let merged := EventStream.merge [clickStream, downStream]
    (evalStream merged trace trivialFilter).length == 3

/-! ## 5. Stream evaluation: throttle (Vega v5.30.0 strict >, init -1)

Throttle with strict `>` and init `-1` using absolute epoch-ms timestamps,
matching Vega's Date.now() contract.

Absolute origin test: input ms [1000, 1100, 1101, 1150, 1202], pause 100ms.
- 1000: 1e9 - (-1) = 1e9+1 > 1e8 → passes, lastEmit = 1e9
- 1100: 1.1e9 - 1e9 = 1e8 > 1e8 → NO (strict >) → suppressed
- 1101: 1.101e9 - 1e9 = 1.01e8 > 1e8 → passes, lastEmit = 1.101e9
- 1150: 1.15e9 - 1.101e9 = 4.9e7 > 1e8 → NO → suppressed
- 1202: 1.202e9 - 1.101e9 = 1.01e8 > 1e8 → passes
Result: [1000, 1101, 1202] (3 events). -/

-- Absolute-origin throttle: [1000,1100,1101,1150,1202] pause=100 → [1000,1101,1202]
#guard
    let events : List (TimedEvent Unit) := [
      mkTimed (mkClick 1000),
      mkTimed (mkClick 1100),
      mkTimed (mkClick 1101),
      mkTimed (mkClick 1150),
      mkTimed (mkClick 1202)
    ]
    let throttled := applyThrottle events (100 * 1000000)
    throttled.length == 3

-- Verify exact events that pass: 1000ms, 1101ms, 1202ms
#guard
    let events : List (TimedEvent Unit) := [
      mkTimed (mkClick 1000),
      mkTimed (mkClick 1100),
      mkTimed (mkClick 1101),
      mkTimed (mkClick 1150),
      mkTimed (mkClick 1202)
    ]
    let throttled := applyThrottle events (100 * 1000000)
    match throttled with
    | [a, b, c] =>
      a.deliveryTime.ticks == 1000 * 1000000 &&
      b.deliveryTime.ticks == 1101 * 1000000 &&
      c.deliveryTime.ticks == 1202 * 1000000
    | _ => false

-- Explicit zero throttle: strict >0 suppresses same-time events after first.
-- Events at ms 100, 100: second has 0-(-1)=...wait, let's use real timestamps.
-- t=100e6, lastEmit after first = 100e6. Second: 100e6-100e6=0, 0>0? No → suppressed.
#guard
    let events : List (TimedEvent Unit) := [mkTimed (mkClick 100), mkTimed (mkClick 100)]
    let throttled := applyThrottle events 0
    -- First passes (100e6-(-1)>0), second suppressed (0>0 false)
    throttled.length == 1

-- Explicit zero throttle: distinct timestamps still pass (strict >0).
#guard
    let events : List (TimedEvent Unit) := [mkTimed (mkClick 100), mkTimed (mkClick 101)]
    let throttled := applyThrottle events 0
    -- First: 100e6-(-1)>0 yes. Second: 101e6-100e6=1e6>0 yes.
    throttled.length == 2

-- Negative throttle window is the identity (all events pass through).
#guard
    let events : List (TimedEvent Unit) := [mkTimed (mkClick 100), mkTimed (mkClick 200)]
    (applyThrottle events (-1)).length == events.length

/-! ## 6. Stream evaluation: debounce (explicit scheduler)

Debounce with explicit scheduler: each event schedules delivery at
deadline = deliveryTime + window.  If next event arrives before
deadline, pending is cancelled.  Last event delivers at deadline
(finite horizon). -/

-- Debounce with 150ms window: events at 1000000ms, 1000100ms, 1000400ms.
-- First: deadline 1000150ms, next at 1000100ms < 1000150ms → cancelled.
-- Second: deadline 1000250ms, next at 1000400ms > 1000250ms → delivers.
-- Third: last → delivers at deadline 1000550ms (finite horizon).
#guard
    let events : List (TimedEvent Unit) := [
      mkTimed (mkClick 1000000),
      mkTimed (mkClick 1000100),
      mkTimed (mkClick 1000400)
    ]
    let debounced := applyDebounce events (150 * 1000000)
    debounced.length == 2

-- Debounce delivery time is at the deadline, not the event time.
#guard
    let events : List (TimedEvent Unit) := [mkTimed (mkClick 1000000)]
    let debounced := applyDebounce events (150 * 1000000)
    debounced.length == 1 &&
    match debounced.head? with
    | some te => te.deliveryTime.ticks == 1000150 * 1000000
    | none => false

/-! ## 6a. Throttle→debounce pipeline (Vega v5.30.0)

Throttle 100ms then debounce 200ms on input [1000, 1050, 1101, 1200]:
- Throttle 100ms:
  - 1000: passes (init -1). 1050: skip (50≤100). 1101: passes (101>100). 1200: skip (99≤100).
  - Throttle output: [1000, 1101]
- Debounce 200ms on [1000, 1101]:
  - 1000: deadline 1200ms. Next at 1101ms < 1200ms → cancelled.
  - 1101: last → delivers at deadline 1301ms (finite horizon).
  - Debounce output: [1101 at delivery 1301ms]
Only payload 1101 delivers at 1301ms under deterministic deadlines. -/

-- Throttle 100→debounce 200 pipeline: only 1 event survives.
#guard
    let events : List (TimedEvent Unit) := [
      mkTimed (mkClick 1000),
      mkTimed (mkClick 1050),
      mkTimed (mkClick 1101),
      mkTimed (mkClick 1200)
    ]
    let throttled := applyThrottle events (100 * 1000000)
    let debounced := applyDebounce throttled (200 * 1000000)
    debounced.length == 1

-- The surviving event has payload time 1101ms and delivery time 1301ms.
#guard
    let events : List (TimedEvent Unit) := [
      mkTimed (mkClick 1000),
      mkTimed (mkClick 1050),
      mkTimed (mkClick 1101),
      mkTimed (mkClick 1200)
    ]
    let throttled := applyThrottle events (100 * 1000000)
    let debounced := applyDebounce throttled (200 * 1000000)
    match debounced.head? with
    | some te =>
      te.event.timestamp.ticks == 1101 * 1000000 &&
      te.deliveryTime.ticks == 1301 * 1000000
    | none => false

-- Pipeline via evalStream using .throttleStream wrapper.
#guard
    let trace : EventTrace Unit := ⟨[
      mkClick 1000, mkClick 1050, mkClick 1101, mkClick 1200
    ]⟩
    let inner : EventStream String := .selector { eventType := .pointer .click }
    let stream := EventStream.throttleStream inner { throttle := some 100, debounce := some 200 }
    let out := evalStream stream trace trivialFilter
    out.length == 1 &&
    match out.deliveries.head? with
    | some te =>
      te.event.timestamp.ticks == 1101 * 1000000 &&
      te.deliveryTime.ticks == 1301 * 1000000
    | none => false

/-! ## 7. Stream evaluation: between/gate (handler registration) -/

-- Trace: mousedown@100, mousemove@200, mousemove@300, mouseup@400, mousemove@500.
-- Expected: only mousemove@200 and mousemove@300 pass.
#guard
    let trace : EventTrace Unit := ⟨[
      mkMousedown 100, mkMousemove 200, mkMousemove 300, mkMouseup 400, mkMousemove 500
    ]⟩
    let startStream : EventStream String := .selector { eventType := .pointer .mousedown }
    let endStream : EventStream String := .selector { eventType := .pointer .mouseup }
    let innerStream : EventStream String := .selector { eventType := .pointer .mousemove }
    let gated := EventStream.between startStream endStream innerStream
    (evalStream gated trace trivialFilter).length == 2

-- No events pass when the gate never opens.
#guard
    let trace : EventTrace Unit := ⟨[mkMousemove 100, mkMousemove 200, mkMouseup 300]⟩
    let startStream : EventStream String := .selector { eventType := .pointer .mousedown }
    let endStream : EventStream String := .selector { eventType := .pointer .mouseup }
    let innerStream : EventStream String := .selector { eventType := .pointer .mousemove }
    let gated := EventStream.between startStream endStream innerStream
    (evalStream gated trace trivialFilter).length == 0

/-! ## 8. Equal-timestamp ordering -/

/-- Events at the same timestamp preserve input order in the trace. -/
example :
    let trace : EventTrace Unit := ⟨[mkClick 100, mkMousedown 100, mkMousemove 100]⟩
    trace.isOrdered = true := rfl

-- Selector evaluation preserves order for equal timestamps.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 100, mkClick 100, mkClick 100]⟩
    let stream : EventStream String := .selector { eventType := .pointer .click }
    (evalStream stream trace trivialFilter).length == 3

/-! ## 9. Timer event generation

`generateTimerEventsWithElapsed` is the binary test helper: callback takes
(timestamp, elapsed) matching Vega's timer `{timestamp, elapsed}`.
`generateTimerEvents` wraps it with a unary callback (legacy API). -/

-- Timer generates events at the specified interval within the trace span.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 0, mkClick 1000]⟩
    let timerEvents := generateTimerEventsWithElapsed trace 500 (fun _ _ => ())
    timerEvents.length == 3

-- Timer with zero interval generates no events.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 0, mkClick 1000]⟩
    let timerEvents := generateTimerEventsWithElapsed trace 0 (fun _ _ => ())
    timerEvents.length == 0

-- Timer over empty trace generates no events.
#guard
    let trace : EventTrace Unit := EventTrace.empty Unit
    let timerEvents := generateTimerEventsWithElapsed trace 100 (fun _ _ => ())
    timerEvents.length == 0

/-! ## 10. Embedding/projection round-trips -/

/-- Simple selection -> extended -> simple is the identity. -/
example :
    let simple : Silmaril.Formats.VegaLite.SelectionDef String :=
      { name := "brush", select := .interval, fields := some ["x", "y"] }
    (SelectionDefExt.ofSimple simple).toSimple = simple := rfl

/-- Extended selection -> simple -> extended preserves simple fields. -/
example :
    let ext : SelectionDefExt String := {
      name := "pts", select := .point, fields := some ["color"],
      on := some (.selector { eventType := .pointer .click }),
      nearest := true
    }
    let roundtripped := SelectionDefExt.ofSimple ext.toSimple
    roundtripped.name = ext.name := rfl

example :
    let ext : SelectionDefExt String := {
      name := "pts", select := .point, fields := some ["color"],
      on := some (.selector { eventType := .pointer .click }),
      nearest := true
    }
    let roundtripped := SelectionDefExt.ofSimple ext.toSimple
    -- The event binding is lost in the round trip (forgetful projection)
    roundtripped.on = none := rfl

/-! ## 11. Mark type round-trips -/

example : MarkType.ofVegaString? "rect" = some .rect := rfl
example : MarkType.ofVegaString? "symbol" = some .symbol := rfl
example : MarkType.ofVegaString? "unknown" = none := rfl

/-! ## 12. Throttle parameter bridge to nanoseconds -/

example : ({ throttle := some 100 : ThrottleParams }).throttleNanos = some 100000000 := rfl
example : ({ debounce := some 50 : ThrottleParams }).debounceNanos = some 50000000 := rfl
-- No modifier → none → not active
example : ({} : ThrottleParams).isActive = false := rfl
-- Explicit zero IS active (some 0)
example : ({ throttle := some 0 : ThrottleParams }).isActive = true := rfl
example : ({ throttle := some 1 : ThrottleParams }).isActive = true := rfl
-- None → no nanos
example : ({} : ThrottleParams).throttleNanos = none := rfl
example : ({} : ThrottleParams).debounceNanos = none := rfl

/-! ## 13. Selection condition structure -/

example :
    let cond := SelectionCondition.param (F := String) "brush"
    let negated := SelectionCondition.not cond
    let combined := SelectionCondition.and cond negated
    combined = .and (.param "brush") (.not (.param "brush")) := rfl

/-! ## 14. Selector print (string form)

`EventSelector.print` calls `toString` on `Nat` (for throttle/debounce
values), which uses `Nat.repr`.  `Nat.repr` is `@[extern]` and not
kernel-reducible, so tests with numeric output use `#guard`. -/

/-- A simple click selector prints to "click". -/
example :
    EventSelector.print ({ eventType := .pointer .click : EventSelector String })
    = "click" := rfl

/-- A window-sourced keydown selector prints to "window:keydown". -/
example :
    EventSelector.print
    ({ eventType := .keyboard .keydown, source := some .window : EventSelector String })
    = "window:keydown" := rfl

/-- A mark-targeted click selector prints to "@points:click". -/
example :
    EventSelector.print
    ({ eventType := .pointer .click, markname := some "points" : EventSelector String })
    = "@points:click" := rfl

-- A throttled click selector prints with the throttle suffix.
#guard
    EventSelector.print
    ({ eventType := .pointer .click,
       throttleParams := { throttle := some 100 } : EventSelector String })
    == "click{100}"

-- A throttle+debounce selector prints both values.
#guard
    EventSelector.print
    ({ eventType := .pointer .click,
       throttleParams := { throttle := some 100, debounce := some 50 } : EventSelector String })
    == "click{100, 50}"

-- Explicit zero prints {0}.
#guard
    EventSelector.print
    ({ eventType := .pointer .click,
       throttleParams := { throttle := some 0 } : EventSelector String })
    == "click{0}"

-- No throttle params → no suffix.
#guard
    EventSelector.print
    ({ eventType := .pointer .click : EventSelector String })
    == "click"

/-- A filtered selector prints with bracket expressions. -/
example :
    EventSelector.print
    ({ eventType := .pointer .click,
       filter := ["event.shiftKey"] : EventSelector String })
    = "click[event.shiftKey]" := rfl

/-- Multiple filters are concatenated. -/
example :
    EventSelector.print
    ({ eventType := .pointer .click,
       filter := ["event.shiftKey", "event.button === 0"] : EventSelector String })
    = "click[event.shiftKey][event.button === 0]" := rfl

/-! ## 15. Consume effect generation

Consume produces explicit effects (both preventDefault and stopPropagation)
for every delivered event, after downstream receives. -/

-- Consuming a stream generates one ConsumeEffect per delivered event.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 100, mkClick 200]⟩
    let inner : EventStream String := .selector { eventType := .pointer .click }
    let consumed := EventStream.consumeStream inner
    let out := evalStream consumed trace trivialFilter
    out.consumeEffects.length == 2

-- Consume effects have both preventDefault and stopPropagation true.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 100]⟩
    let inner : EventStream String := .selector { eventType := .pointer .click }
    let consumed := EventStream.consumeStream inner
    let out := evalStream consumed trace trivialFilter
    match out.consumeEffects.head? with
    | some eff => eff.preventDefault && eff.stopPropagation
    | none => false

-- Deliveries pass through unchanged by consume.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 100, mkClick 200]⟩
    let inner : EventStream String := .selector { eventType := .pointer .click }
    let consumed := EventStream.consumeStream inner
    let out := evalStream consumed trace trivialFilter
    out.length == 2

/-! ## 16. Delivery time visibility

Downstream operators see delivery time independently of payload time.
Debounce shifts delivery time to the deadline. -/

-- After debounce, delivery time differs from payload time.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 1000000]⟩
    let inner : EventStream String := .selector { eventType := .pointer .click }
    let stream := EventStream.throttleStream inner { debounce := some 200 }
    let out := evalStream stream trace trivialFilter
    match out.deliveries.head? with
    | some te =>
      -- Payload time: 1000000ms in nanos
      let payloadNs := te.event.timestamp.ticks
      -- Delivery time: 1000000ms + 200ms in nanos
      let deliveryNs := te.deliveryTime.ticks
      payloadNs == 1000000 * 1000000 &&
      deliveryNs == (1000000 + 200) * 1000000
    | none => false

/-! ## 17. Throttle strict > with init -1 boundary

The init -1 semantics means the first event passes when
`timestamp - (-1) > window`, i.e., `timestamp + 1 > window`.
For small test timestamps this may suppress the first event,
matching Vega's Date.now() contract (epoch-ms timestamps). -/

-- With a small timestamp and large window, the first event is suppressed.
#guard
    let events : List (TimedEvent Unit) := [mkTimed (mkClick 0)]
    let throttled := applyThrottle events (100 * 1000000)
    -- 0 - (-1) = 1, 1 > 100000000? No -> suppressed
    throttled.length == 0

-- With a large timestamp, init -1 passes the first event.
#guard
    let events : List (TimedEvent Unit) := [mkTimed (mkClick 1000000)]
    let throttled := applyThrottle events (100 * 1000000)
    -- 1e12 - (-1) > 1e8? Yes -> passes
    throttled.length == 1

/-! ## 18. Selector string parser -/

-- Parse a simple event type.
#guard
    match EventStream.parse "click" with
    | .ok (.selector sel) => decide (sel.eventType = .pointer .click)
    | _ => false

-- Parse a window-sourced selector.
#guard
    match EventStream.parse "window:keydown" with
    | .ok (.selector sel) =>
      decide (sel.eventType = .keyboard .keydown) &&
      decide (sel.source = some .window)
    | _ => false

-- Parse a mark-targeted selector.
#guard
    match EventStream.parse "@points:click" with
    | .ok (.selector sel) =>
      decide (sel.eventType = .pointer .click) &&
      decide (sel.source = some (.markName "points"))
    | _ => false

-- Parse a filtered selector.
#guard
    match EventStream.parse "click[event.shiftKey]" with
    | .ok (.selector sel) =>
      decide (sel.eventType = .pointer .click) &&
      decide (sel.filter = ["event.shiftKey"])
    | _ => false

-- Parse with throttle params → .throttleStream wrapper (pipeline separation).
#guard
    match EventStream.parse "click{100}" with
    | .ok stream =>
      match stream with
      | EventStream.throttleStream inner params =>
        match inner with
        | .selector sel =>
          decide (sel.eventType = .pointer .click) &&
          decide (params.throttle = some 100)
        | _ => false
      | _ => false
    | _ => false

-- Parse with throttle and debounce → .throttleStream wrapper.
#guard
    match EventStream.parse "click{100, 50}" with
    | .ok stream =>
      match stream with
      | EventStream.throttleStream inner params =>
        match inner with
        | .selector sel =>
          decide (sel.eventType = .pointer .click) &&
          decide (params.throttle = some 100) &&
          decide (params.debounce = some 50)
        | _ => false
      | _ => false
    | _ => false

-- Parse explicit zero throttle → .throttleStream with some 0.
#guard
    match EventStream.parse "click{0}" with
    | .ok stream =>
      match stream with
      | EventStream.throttleStream inner params =>
        match inner with
        | .selector sel =>
          decide (sel.eventType = .pointer .click) &&
          decide (params.throttle = some 0)
        | _ => false
      | _ => false
    | _ => false

-- Unknown event type returns typed error.
#guard
    match EventStream.parse "nonexistent" with
    | .error (.unknownEventType "nonexistent") => true
    | _ => false

-- Empty input returns typed error.
#guard
    match EventStream.parse "" with
    | .error .emptyInput => true
    | _ => false

/-! ## 18a. Bracket parser: merge -/

-- Parse [click, keydown] → merge of two selectors.
#guard
    match EventStream.parse "[click, keydown]" with
    | .ok (.merge streams) =>
      match streams with
      | [.selector s1, .selector s2] =>
        decide (s1.eventType = .pointer .click) &&
        decide (s2.eventType = .keyboard .keydown)
      | _ => false
    | _ => false

-- Parse [click, keydown, mousemove] → merge of three selectors.
#guard
    match EventStream.parse "[click, keydown, mousemove]" with
    | .ok (.merge streams) => streams.length == 3
    | _ => false

/-! ## 18b. Bracket parser: between -/

-- Parse [mousedown, mouseup] > mousemove → between.
#guard
    match EventStream.parse "[mousedown, mouseup] > mousemove" with
    | .ok (.between startS endS innerS) =>
      match startS, endS, innerS with
      | .selector s1, .selector s2, .selector s3 =>
        decide (s1.eventType = .pointer .mousedown) &&
        decide (s2.eventType = .pointer .mouseup) &&
        decide (s3.eventType = .pointer .mousemove)
      | _, _, _ => false
    | _ => false

-- Parse VL interval default: [pointerdown, window:pointerup] > window:pointermove!
-- Vega v5.30.0 pipeline: source → between → filter → throttle → debounce → consume.
-- The parser hoists modifiers (consume, throttle) OUTSIDE between to match.
#guard
    match EventStream.parse "[pointerdown, window:pointerup] > window:pointermove!" with
    | .ok (.consumeStream (.between startS endS innerS)) =>
      match startS, endS with
      | .selector s1, .selector s2 =>
        let startOk := decide (s1.eventType = .pointer .pointerdown)
        let endOk := decide (s2.eventType = .pointer .pointerup) &&
                     decide (s2.source = some .window)
        -- Inner is a bare selector (modifiers hoisted outside between)
        let innerOk := match innerS with
          | .selector s3 =>
            decide (s3.eventType = .pointer .pointermove) &&
            decide (s3.source = some .window)
          | _ => false
        startOk && endOk && innerOk
      | _, _ => false
    | _ => false

/-! ## 18c. Bracket parser: consume wrapping -/

-- Parse click! → consumeStream wrapping selector.
#guard
    match EventStream.parse "click!" with
    | .ok (.consumeStream (.selector sel)) =>
      decide (sel.eventType = .pointer .click)
    | _ => false

-- Parse click{100}! → consumeStream wrapping throttleStream wrapping selector.
#guard
    match EventStream.parse "click{100}!" with
    | .ok (.consumeStream stream) =>
      match stream with
      | EventStream.throttleStream (.selector sel) params =>
        decide (sel.eventType = .pointer .click) &&
        decide (params.throttle = some 100)
      | _ => false
    | _ => false

/-! ## 19. Merge forwards all deliveries (no dedup)

Merge forwards EVERY delivery from every branch, including one source
event delivered via multiple branches.  This matches Vega v5.30.0
`EventStream.merge`, which calls `targets().add(s)` on the same child
stream for each source — no dedup.  -/

-- Same trace event matched by two branches appears twice in merge output.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 100]⟩
    let branch1 : EventStream String := .selector { eventType := .pointer .click }
    let branch2 : EventStream String := .selector { eventType := .pointer .click }
    let merged := EventStream.merge [branch1, branch2]
    (evalStream merged trace trivialFilter).length == 2

-- Three branches forwarding the same event → three deliveries.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 100]⟩
    let branches := List.replicate 3
      (EventStream.selector ({ eventType := .pointer .click } : EventSelector String))
    let merged := EventStream.merge branches
    (evalStream merged trace trivialFilter).length == 3

/-! ## 20. Explicit tie fixtures (Vega v5.30.0)

Equal-time behavior is scheduler/registration order within a SINGLE
`between` construct.  The start handler is registered before the end
handler, so at the same delivery time the start callback fires first
(gate opens before close).

This is **per-construct ordering**, NOT a universal start-before-end
guarantee across distinct source callbacks. -/

-- Tie: open and inner at same time, close later → inner passes.
#guard
    let trace : EventTrace Unit := ⟨[
      mkMousedown 100, mkMousemove 100, mkMouseup 200
    ]⟩
    let startStream : EventStream String := .selector { eventType := .pointer .mousedown }
    let endStream : EventStream String := .selector { eventType := .pointer .mouseup }
    let innerStream : EventStream String := .selector { eventType := .pointer .mousemove }
    let gated := EventStream.between startStream endStream innerStream
    -- Gate opens at 100 (start fires first by registration order).
    -- mousemove@100: last transition ≤ 100 is (100,open) → passes.
    (evalStream gated trace trivialFilter).length == 1

-- Tie: open and close at same time → gate opens then immediately closes.
-- Inner event at same time does NOT pass (final state at t=100 is closed).
#guard
    let trace : EventTrace Unit := ⟨[
      mkMousedown 100, mkMouseup 100, mkMousemove 100
    ]⟩
    let startStream : EventStream String := .selector { eventType := .pointer .mousedown }
    let endStream : EventStream String := .selector { eventType := .pointer .mouseup }
    let innerStream : EventStream String := .selector { eventType := .pointer .mousemove }
    let gated := EventStream.between startStream endStream innerStream
    -- At t=100: transitions are [(100,open), (100,close)].
    -- Last relevant transition for mousemove@100 is close → does not pass.
    (evalStream gated trace trivialFilter).length == 0

-- Tie: open and close at same time, inner event AFTER → gate stays closed.
#guard
    let trace : EventTrace Unit := ⟨[
      mkMousedown 100, mkMouseup 100, mkMousemove 150
    ]⟩
    let startStream : EventStream String := .selector { eventType := .pointer .mousedown }
    let endStream : EventStream String := .selector { eventType := .pointer .mouseup }
    let innerStream : EventStream String := .selector { eventType := .pointer .mousemove }
    let gated := EventStream.between startStream endStream innerStream
    -- Gate opens at 100, then closes at 100. mousemove@150: last transition is close.
    (evalStream gated trace trivialFilter).length == 0

-- Registration order within between: start before end, demonstrated by
-- an inner event that passes only because the gate opens first at the tie.
#guard
    let trace : EventTrace Unit := ⟨[
      mkMousedown 100, mkMousemove 150, mkMouseup 200
    ]⟩
    let startStream : EventStream String := .selector { eventType := .pointer .mousedown }
    let endStream : EventStream String := .selector { eventType := .pointer .mouseup }
    let innerStream : EventStream String := .selector { eventType := .pointer .mousemove }
    let gated := EventStream.between startStream endStream innerStream
    let out := evalStream gated trace trivialFilter
    -- Standard case: gate opens at 100, mousemove@150 passes, closes at 200.
    out.length == 1 &&
    match out.deliveries.head? with
    | some te => te.deliveryTime.ticks == 150 * 1000000
    | none => false

/-! ## 21. StreamOutput helpers -/

-- StreamOutput.events extracts raw events.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 100, mkClick 200]⟩
    let stream : EventStream String := .selector { eventType := .pointer .click }
    let out := evalStream stream trace trivialFilter
    out.events.length == 2

-- StreamOutput.empty has no deliveries.
#guard
    (StreamOutput.empty Unit).length == 0

/-! ## 22. DebouncePolicy: flushAll vs noFlush

The debounce policy controls what happens to the final pending event.
`flushAll` (default) delivers at deadline; `noFlush` discards it. -/

-- flushAll (default): single event delivers at deadline.
#guard
    let events : List (TimedEvent Unit) := [mkTimed (mkClick 1000000)]
    let debounced := applyDebounce events (150 * 1000000)
    debounced.length == 1

-- noFlush: single event (last pending) is discarded.
#guard
    let events : List (TimedEvent Unit) := [mkTimed (mkClick 1000000)]
    let debounced := applyDebounce events (150 * 1000000) .noFlush
    debounced.length == 0

-- noFlush: burst with gap — first event's timer fires (gap to second), second discarded.
#guard
    let events : List (TimedEvent Unit) := [
      mkTimed (mkClick 1000000),
      mkTimed (mkClick 1000400)
    ]
    -- Window 150ms. First: deadline 1000150ms. Second at 1000400ms > deadline → first delivers.
    -- Second is last → noFlush discards.
    let debounced := applyDebounce events (150 * 1000000) .noFlush
    debounced.length == 1

-- flushAll: same burst — both deliver (second at deadline).
#guard
    let events : List (TimedEvent Unit) := [
      mkTimed (mkClick 1000000),
      mkTimed (mkClick 1000400)
    ]
    let debounced := applyDebounce events (150 * 1000000) .flushAll
    debounced.length == 2

/-! ## 23. Explicit zero debounce

With `windowNanos = 0`, the debounce operator IS in the pipeline.
Each event schedules delivery at `deliveryTime + 0`.  Successive events
at the same time cancel each other. -/

-- Explicit zero debounce: events at different times all pass (flushAll).
#guard
    let events : List (TimedEvent Unit) := [
      mkTimed (mkClick 100),
      mkTimed (mkClick 200),
      mkTimed (mkClick 300)
    ]
    -- Each event: deadline = deliveryTime + 0.
    -- Next at 200ms > 100ms+0=100ms → first delivers.
    -- Next at 300ms > 200ms+0=200ms → second delivers.
    -- Third is last → flushAll delivers.
    let debounced := applyDebounce events 0
    debounced.length == 3

-- Explicit zero debounce: same-time events collapse to last (flushAll).
#guard
    let events : List (TimedEvent Unit) := [
      mkTimed (mkClick 100),
      mkTimed (mkClick 100),
      mkTimed (mkClick 100)
    ]
    -- Deadline = 100e6+0=100e6. Next at 100e6 > 100e6? No → cancelled.
    -- Same for second. Third is last → flushAll delivers at 100e6.
    let debounced := applyDebounce events 0
    debounced.length == 1

/-! ## 24. Independent between constructs (scheduler order)

Two independent `between` constructs on the same trace do NOT interfere
with each other.  Each has its own gate state driven by its own start/end
streams.  At equal times, ordering is per-construct (not cross-construct). -/

-- Two independent gates: one opens at t=100, the other at t=200.
-- Each gates a different inner stream. They don't interfere.
#guard
    let trace : EventTrace Unit := ⟨[
      mkMousedown 100, mkMousemove 150, mkMouseup 200,
      mkKeydown 200, mkMousemove 250
    ]⟩
    -- Gate 1: mousedown→mouseup gates mousemove
    let gate1Start : EventStream String := .selector { eventType := .pointer .mousedown }
    let gate1End : EventStream String := .selector { eventType := .pointer .mouseup }
    let gate1Inner : EventStream String := .selector { eventType := .pointer .mousemove }
    let gated1 := EventStream.between gate1Start gate1End gate1Inner
    -- Gate 2: keydown→mouseup (already closed) gates mousemove
    -- (This gate opens at t=200, but mouseup also fires at t=200;
    --  the gate opens then immediately closes by per-construct order.)
    let gate2Start : EventStream String := .selector { eventType := .keyboard .keydown }
    let gate2End : EventStream String := .selector { eventType := .pointer .mouseup }
    let gate2Inner : EventStream String := .selector { eventType := .pointer .mousemove }
    let gated2 := EventStream.between gate2Start gate2End gate2Inner
    -- Gate 1: mousemove@150 passes (gate open from 100 to 200).
    --         mousemove@250 does NOT pass (gate closed after 200).
    let out1 := evalStream gated1 trace trivialFilter
    -- Gate 2: at t=200, keydown opens then mouseup closes. mousemove@250: closed.
    --         mousemove@150: before gate2 opens → closed.
    let out2 := evalStream gated2 trace trivialFilter
    out1.length == 1 && out2.length == 0

/-! ## 25. Parsed between + evalStream integration

Parse the VL interval default and evaluate it against a trace. -/

-- Parse and evaluate [pointerdown, window:pointerup] > window:pointermove!
-- With consume OUTSIDE between (Vega v5.30.0 pipeline order),
-- consume effects are generated only for events that pass the gate.
#guard
    match EventStream.parse "[pointerdown, window:pointerup] > window:pointermove!" with
    | .ok stream =>
      let trace : EventTrace Unit := ⟨[
        -- pointerdown on view at t=100 (opens gate)
        mkEvent (.pointer .pointerdown) .view 100,
        -- pointermove on window at t=200 (should pass: gate open, matches inner)
        mkEvent (.pointer .pointermove) .window 200,
        -- pointerup on window at t=300 (closes gate)
        mkEvent (.pointer .pointerup) .window 300,
        -- pointermove on window at t=400 (should NOT pass: gate closed)
        mkEvent (.pointer .pointermove) .window 400
      ]⟩
      let out := evalStream stream trace trivialFilter
      -- One event passes (pointermove@200) through the gate.
      -- Consume wraps between, so only the 1 gated delivery gets a consume effect.
      out.length == 1 &&
      out.consumeEffects.length == 1 &&
      match out.deliveries.head? with
      | some te => te.deliveryTime.ticks == 200 * 1000000
      | none => false
    | _ => false

/-! ## 26. Clock projection: near-epoch fixture

With t=0 ms and pause=1 ms, the first event at t=0 is compared against
init lastEmit=-1 (in clock units).  `0 - (-1) = 1`, strict `1 > 1` is
false, so the event is SUPPRESSED.  This is correct per Vega's
`Date.now()` clock: `-1` is 1 ms before epoch, and `0 - (-1) = 1` does
not exceed the 1 ms window.

Both ms and ns modes agree here because t=0 is ms-aligned. -/

-- Near-epoch: t=0, pause=1ms → suppressed (both clocks).
#guard
    let events : List (TimedEvent Unit) := [mkTimed (mkClick 0)]
    let ms := applyThrottle events (1 * 1000000) .millisecond
    let ns := applyThrottle events (1 * 1000000) .nanosecond
    ms.length == 0 && ns.length == 0

-- Near-epoch: t=0, pause=0ms → passes (0 - (-1) = 1 > 0 is true).
#guard
    let events : List (TimedEvent Unit) := [mkTimed (mkClick 0)]
    let ms := applyThrottle events 0 .millisecond
    let ns := applyThrottle events 0 .nanosecond
    ms.length == 1 && ns.length == 1

/-! ## 27. Clock projection: ms/ns divergence fixture

Two events at 1000 ms and 1001.000001 ms (= 1001000001 ns), with
pause = 1 ms (= 1000000 ns).

**Millisecond mode:**  First at 1000 ms (passes, 1000-(-1)=1001 > 1).
Second at 1001 ms: `1001 - 1000 = 1`, strict `1 > 1` is false → suppressed.

**Nanosecond mode:**  First at 1000000000 ns (passes).
Second at 1001000001 ns: `1001000001 - 1000000000 = 1000001`, strict
`1000001 > 1000000` is true → passes.

This is the canonical divergence: same-ms timestamps that differ by 1 ns. -/

#guard
    let events : List (TimedEvent Unit) := [
      mkTimed (mkClickNs ⟨1000 * 1000000⟩),
      mkTimed (mkClickNs ⟨1001 * 1000000 + 1⟩)
    ]
    let ms := applyThrottle events (1 * 1000000) .millisecond
    let ns := applyThrottle events (1 * 1000000) .nanosecond
    -- ms mode: second event suppressed (same-ms boundary)
    ms.length == 1 &&
    -- ns mode: second event passes (1 ns over threshold)
    ns.length == 2

/-! ## 28. Consume scope: effects only for gated events

With consume OUTSIDE between (Vega v5.30.0 pipeline), events before the
gate opens or after it closes produce NO consume effects—they aren't
delivered through between, so consumeStream never sees them. -/

-- Events outside gate: zero consume effects.
#guard
    let trace : EventTrace Unit := ⟨[
      -- pointermove BEFORE gate opens (should be suppressed and no consume effect)
      mkEvent (.pointer .pointermove) .window 50,
      -- pointerdown opens gate at t=100
      mkEvent (.pointer .pointerdown) .view 100,
      -- pointermove INSIDE gate (passes, one consume effect)
      mkEvent (.pointer .pointermove) .window 200,
      -- pointerup closes gate at t=300
      mkEvent (.pointer .pointerup) .window 300,
      -- pointermove AFTER gate closes (suppressed, no consume effect)
      mkEvent (.pointer .pointermove) .window 400
    ]⟩
    match EventStream.parse "[pointerdown, window:pointerup] > window:pointermove!" with
    | .ok stream =>
      let out := evalStream stream trace trivialFilter
      -- Only the gated pointermove@200 passes and gets a consume effect.
      out.length == 1 &&
      out.consumeEffects.length == 1
    | _ => false

-- Between without consume: same trace, no consume effects at all.
#guard
    let trace : EventTrace Unit := ⟨[
      mkEvent (.pointer .pointermove) .window 50,
      mkEvent (.pointer .pointerdown) .view 100,
      mkEvent (.pointer .pointermove) .window 200,
      mkEvent (.pointer .pointerup) .window 300,
      mkEvent (.pointer .pointermove) .window 400
    ]⟩
    -- Without !, no consume wrapping.
    match EventStream.parse "[pointerdown, window:pointerup] > window:pointermove" with
    | .ok stream =>
      let out := evalStream stream trace trivialFilter
      out.length == 1 &&
      out.consumeEffects.length == 0
    | _ => false

/-! ## 29. Existing throttle tests: ms-aligned timestamps unchanged

Verify that existing ms-aligned throttle tests produce the same results
with the default `.millisecond` clock as before the clock parameter was added.
Events at 100ms, 150ms, 200ms, 350ms with pause=100ms:
- 100ms: passes (100 - (-1) = 101 > 100)
- 150ms: suppressed (150 - 100 = 50, not > 100)
- 200ms: suppressed (200 - 100 = 100, not > 100, strict >)
- 350ms: passes (350 - 100 = 250 > 100) -/

#guard
    let events : List (TimedEvent Unit) := [
      mkTimed (mkClick 100),
      mkTimed (mkClick 150),
      mkTimed (mkClick 200),
      mkTimed (mkClick 350)
    ]
    -- Default clock (.millisecond) gives same result as before.
    let msResult := applyThrottle events (100 * 1000000)
    -- Explicit nanosecond also agrees (all timestamps are ms-aligned).
    let nsResult := applyThrottle events (100 * 1000000) .nanosecond
    msResult.length == 2 && nsResult.length == 2

/-! ## 30. Timer stream with explicit host deliveries

Timer events are **host-provided** via `EvalConfig.timerEvents`, keyed
by interval in ms.  `generateTimerEventsWithElapsed` is a **named test
helper** for constructing timer events from a trace span — the evaluator
does not call it internally.

Pinned upstream: `vega-dataflow/src/EventStream.js` timer constructor
uses `setInterval(cb, ms)` where `cb` pushes `{timestamp: Date.now(), elapsed}`.
The `generateTimerEventsWithElapsed` helper matches this by passing
`(timestamp, elapsed)` to the payload callback. -/

/-- Timer payload callback: receives (timestamp, elapsed), returns Unit. -/
def timerPayload : Nanoseconds → Nanoseconds → Unit := fun _ _ => ()

/-- A standard 500ms test trace starting at 1000ms (two click bookends).
Uses epoch offset 1000ms so throttle init `-1` works correctly
(Vega's sentinel is designed for `Date.now()` which returns large
positive values). -/
def testTrace500 : EventTrace Unit := ⟨[
  mkEvent (.pointer .click) .view 1000,
  mkEvent (.pointer .click) .view 1500
]⟩

/-- Config with explicit host timer deliveries from trace span.
Uses `generateTimerEventsWithElapsed` as the named test helper (not default schedule).
Uses `vegaConsumePolicy` as the consume policy (opt-in, not default). -/
def timerConfig : EvalConfig Unit :=
  { timerEvents := fun interval => generateTimerEventsWithElapsed testTrace500 interval timerPayload
  , consumePolicy := vegaConsumePolicy }

-- Timer stream with 100ms interval: host provides 6 events (0,100,200,300,400,500).
#guard
    let stream := EventStream.timerStream (Expr := String) 100
    let out := evalStreamWith timerConfig stream testTrace500 trivialFilter
    out.length == 6

-- Timer stream with 200ms interval: host provides 3 events (0, 200, 400).
#guard
    let stream := EventStream.timerStream (Expr := String) 200
    let out := evalStreamWith timerConfig stream testTrace500 trivialFilter
    out.length == 3

-- Timer events have eventType = .timer.
#guard
    let trace : EventTrace Unit := ⟨[
      mkEvent (.pointer .click) .view 1000,
      mkEvent (.pointer .click) .view 1100
    ]⟩
    let config : EvalConfig Unit :=
      { timerEvents := fun interval => generateTimerEventsWithElapsed trace interval timerPayload }
    let stream := EventStream.timerStream (Expr := String) 50
    let out := evalStreamWith config stream trace trivialFilter
    out.deliveries.all (fun te => decide (te.event.eventType = .timer))

-- evalStream (legacy config, no timer events) returns empty for timer streams.
#guard
    let stream := EventStream.timerStream (Expr := String) 100
    let out := evalStream stream testTrace500 trivialFilter
    out.length == 0

/-! ## 31. Consume capability: typed effects, not silent skip

Vega v5.30.0 `EventStream.receive` calls `evt.preventDefault()` on the
**original DOM event** without checking whether the method exists.  For
synthetic timer events (`{timestamp, elapsed}` plain objects), this is
a **TypeError** — `preventDefault` is undefined.  The host (browser
error handler) catches/logs this separately.

The model represents this faithfully:
- Consume on ANY event produces `ConsumeEffect` (evaluator always produces effects)
- `ConsumeEffect.capability` classifies supported vs unsupported
- `vegaConsumePolicy` is an **opt-in named policy** (not default);
  the opt-in distinguishes timer (synthetic) vs assumed-DOM events
  but does not replay host errors or guarantee execution order -/

-- Direct concrete EventStream.receive with plain object:
-- Timer event through consumeStream → ConsumeEffect IS produced (not skipped)
-- but capability is .unsupported (Vega TypeError).
#guard
    let stream := EventStream.consumeStream
      (EventStream.timerStream (Expr := String) 100)
    let out := evalStreamWith timerConfig stream testTrace500 trivialFilter
    -- Timer events are delivered...
    out.length == 6 &&
    -- ALL produce ConsumeEffect (Vega calls without guard)...
    out.consumeEffects.length == 6 &&
    -- ...but ALL are classified as unsupported (TypeError at host).
    out.consumeEffects.all (fun ce => !ce.capability.isSupported)

-- Legacy config (default consume policy): all effects are .supported.
#guard
    let legacyConfig : EvalConfig Unit :=
      { timerEvents := fun interval => generateTimerEventsWithElapsed testTrace500 interval timerPayload }
    let stream := EventStream.consumeStream
      (EventStream.timerStream (Expr := String) 100)
    let out := evalStreamWith legacyConfig stream testTrace500 trivialFilter
    -- All 6 timer events get consume effects, all .supported (legacy).
    out.length == 6 &&
    out.consumeEffects.length == 6 &&
    out.consumeEffects.all (fun ce => ce.capability.isSupported)

-- Mixed merge: timer + DOM stream through consumeStream.
-- Timer effects: .unsupported.  DOM effects: .supported.
#guard
    let timerS := EventStream.timerStream (Expr := String) 200
    let domS : EventStream String := .selector { eventType := .pointer .click }
    let merged := EventStream.merge [timerS, domS]
    let stream := EventStream.consumeStream merged
    let out := evalStreamWith timerConfig stream testTrace500 trivialFilter
    -- Timer: 3 events (0, 200, 400). DOM: 2 clicks (0, 500). Total: 5.
    out.length == 5 &&
    -- ALL 5 produce ConsumeEffect (evaluator always produces effects)...
    out.consumeEffects.length == 5 &&
    -- ...2 supported (DOM clicks), 3 unsupported (timer).
    (out.consumeEffects.filter (fun ce => ce.capability.isSupported)).length == 2 &&
    (out.consumeEffects.filter (fun ce => !ce.capability.isSupported)).length == 3

/-! ## 32. Timer under modifier

Timer events through throttle/debounce.  Verifies that timer events
interact correctly with timing-dependent operators. -/

-- Timer through throttle: 100ms interval, 150ms throttle.
-- Timer events at 1000, 1100, 1200, 1300, 1400, 1500 ms.
-- Throttle pass/suppress with strict > and init -1 (ms clock):
--   1000ms: passes (1000 - (-1) = 1001 > 150 ✓), lastEmit=1000
--   1100ms: suppressed (1100 - 1000 = 100, not > 150)
--   1200ms: passes (1200 - 1000 = 200 > 150 ✓), lastEmit=1200
--   1300ms: suppressed (1300 - 1200 = 100, not > 150)
--   1400ms: passes (1400 - 1200 = 200 > 150 ✓), lastEmit=1400
--   1500ms: suppressed (1500 - 1400 = 100, not > 150)
-- Result: 3 events (1000, 1200, 1400).
#guard
    let throttleParams : ThrottleParams := { throttle := some 150 }
    let stream := EventStream.throttleStream
      (EventStream.timerStream (Expr := String) 100) throttleParams
    let out := evalStreamWith timerConfig stream testTrace500 trivialFilter
    out.length == 3

-- Timer through debounce: 100ms interval, 120ms debounce (flushAll).
-- Timer events at 1000, 1100, 1200, 1300, 1400, 1500.
-- Since interval (100ms) < debounce (120ms), each event cancels its
-- predecessor's pending delivery:
--   1000: deadline=1120, next 1100 ≤ 1120 → cancelled
--   1100: deadline=1220, next 1200 ≤ 1220 → cancelled
--   1200: deadline=1320, next 1300 ≤ 1320 → cancelled
--   1300: deadline=1420, next 1400 ≤ 1420 → cancelled
--   1400: deadline=1520, next 1500 ≤ 1520 → cancelled
--   1500: deadline=1620, last → fires at 1620 (flushAll)
-- Result: 1 event (last only), at delivery time 1620.
#guard
    let debounceParams : ThrottleParams := { debounce := some 120 }
    let stream := EventStream.throttleStream
      (EventStream.timerStream (Expr := String) 100) debounceParams
    let out := evalStreamWith timerConfig stream testTrace500 trivialFilter
    out.length == 1

/-! ## 33. Evaluator agreement and timer through selector

`evalStream` = `evalStreamWith (.legacy P)` by definition.  A raw
timer event in the trace can be matched by a selector — both evaluators
handle this identically. -/

-- A raw timer event in the trace matched by a timer selector.
-- This uses the SELECTOR path (not .timerStream) — the event is in the trace.
#guard
    let trace : EventTrace Unit := ⟨[
      mkEvent (.pointer .click) .view 0,
      { timestamp := msToNanos 100, eventType := .timer, source := .view, payload := () },
      mkEvent (.pointer .click) .view 200
    ]⟩
    let timerSelector : EventStream String :=
      .selector { eventType := .timer }
    -- evalStream delivers the timer event from the trace.
    let out := evalStream timerSelector trace trivialFilter
    out.length == 1 &&
    out.deliveries.all (fun te => decide (te.event.eventType = .timer))

-- Agreement: evalStreamWith with legacy config produces the same result
-- as evalStream, even when trace contains raw timer events.
#guard
    let trace : EventTrace Unit := ⟨[
      mkEvent (.pointer .click) .view 0,
      { timestamp := msToNanos 100, eventType := .timer, source := .view, payload := () },
      mkEvent (.pointer .click) .view 200
    ]⟩
    let clickS : EventStream String := .selector { eventType := .pointer .click }
    let legacy := evalStream clickS trace trivialFilter
    let withConfig := evalStreamWith (.legacy Unit) clickS trace trivialFilter
    legacy.length == withConfig.length &&
    legacy.length == 2

-- Consume on a raw timer event from trace (via selector, not .timerStream).
-- Legacy config: effect is .supported (default policy).
-- vegaConsumePolicy config: effect is .unsupported.
#guard
    let trace : EventTrace Unit := ⟨[
      { timestamp := msToNanos 0, eventType := .timer, source := .view, payload := () }
    ]⟩
    let stream := EventStream.consumeStream (.selector { eventType := .timer })
    -- Legacy: effect produced, capability = .supported
    let legacyOut := evalStream stream trace trivialFilter
    let legacyOk := legacyOut.consumeEffects.length == 1 &&
      legacyOut.consumeEffects.all (fun ce => ce.capability.isSupported)
    -- Vega-aware: effect produced, capability = .unsupported
    let vegaConfig : EvalConfig Unit := { consumePolicy := vegaConsumePolicy }
    let vegaOut := evalStreamWith vegaConfig stream trace trivialFilter
    let vegaOk := vegaOut.consumeEffects.length == 1 &&
      vegaOut.consumeEffects.all (fun ce => !ce.capability.isSupported)
    legacyOk && vegaOk

/-! ## 34. isDOMSourced predicate (kernel-verified)

Convenience classification of Vega v5.30.0 event types.
NOT the evaluator's consume mechanism — just a building block for
`vegaConsumePolicy`. -/

-- Timer events are not DOM-sourced.
example : (RawEvent.isDOMSourced
    { timestamp := ⟨0⟩, eventType := .timer, source := .view, payload := () }) = false := rfl

-- Click events are DOM-sourced.
example : (RawEvent.isDOMSourced
    { timestamp := ⟨0⟩, eventType := .pointer .click, source := .view, payload := () }) = true := rfl

-- Keyboard events are DOM-sourced.
example : (RawEvent.isDOMSourced
    { timestamp := ⟨0⟩, eventType := .keyboard .keydown, source := .window, payload := () }) = true := rfl

-- Wheel events are DOM-sourced.
example : (RawEvent.isDOMSourced
    { timestamp := ⟨0⟩, eventType := .wheel, source := .view, payload := () }) = true := rfl

/-! ## 35. ConsumeCapability (kernel-verified) -/

example : ConsumeCapability.supported.isSupported = true := rfl
example : (ConsumeCapability.unsupported "reason").isSupported = false := rfl

end Silmaril.Formats.VegaLite.Events.Tests
