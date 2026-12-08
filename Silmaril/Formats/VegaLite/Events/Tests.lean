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
- `generateTimerEvents` (fuel-based iteration)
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

Throttle with strict `>` and init `-1`.  For realistic (epoch-scale)
timestamps, the first event always passes because
`timestamp - (-1) = timestamp + 1 >> window`.  For small test
timestamps, the init behavior matches Vega's Date.now() contract. -/

-- Throttle with realistic timestamps: 1000000ms, 1000100ms, 1000300ms, window 150ms.
-- First: 1e12 - (-1) > 1.5e8 → passes
-- Second: 1.0001e12 - 1e12 = 1e8 > 1.5e8 → suppressed
-- Third: 1.0003e12 - 1e12 = 3e8 > 1.5e8 → passes
#guard
    let events : List (TimedEvent Unit) := [
      mkTimed (mkClick 1000000),
      mkTimed (mkClick 1000100),
      mkTimed (mkClick 1000300)
    ]
    let throttled := applyThrottle events (150 * 1000000)
    throttled.length == 2

/-- Zero throttle window is the identity. -/
example :
    let events : List (TimedEvent Unit) := [mkTimed (mkClick 100), mkTimed (mkClick 200)]
    applyThrottle events 0 = events := rfl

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

/-! ## 9. Timer event generation -/

-- Timer generates events at the specified interval within the trace span.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 0, mkClick 1000]⟩
    let timerEvents := generateTimerEvents trace 500 (fun _ => ())
    timerEvents.length == 3

-- Timer with zero interval generates no events.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 0, mkClick 1000]⟩
    let timerEvents := generateTimerEvents trace 0 (fun _ => ())
    timerEvents.length == 0

-- Timer over empty trace generates no events.
#guard
    let trace : EventTrace Unit := EventTrace.empty Unit
    let timerEvents := generateTimerEvents trace 100 (fun _ => ())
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

example : ({ throttle := 100 : ThrottleParams }).throttleNanos = 100000000 := rfl
example : ({ debounce := 50 : ThrottleParams }).debounceNanos = 50000000 := rfl
example : ({ throttle := 0, debounce := 0 : ThrottleParams }).isActive = false := rfl
example : ({ throttle := 1 : ThrottleParams }).isActive = true := rfl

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
       throttleParams := { throttle := 100 } : EventSelector String })
    == "click{100}"

-- A throttle+debounce selector prints both values.
#guard
    EventSelector.print
    ({ eventType := .pointer .click,
       throttleParams := { throttle := 100, debounce := 50 } : EventSelector String })
    == "click{100, 50}"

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
    let stream : EventStream String := .selector {
      eventType := .pointer .click,
      throttleParams := { debounce := 200 }
    }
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

-- Parse with throttle params.
#guard
    match EventStream.parse "click{100}" with
    | .ok (.selector sel) =>
      decide (sel.eventType = .pointer .click) &&
      decide (sel.throttleParams.throttle = 100)
    | _ => false

-- Parse with throttle and debounce.
#guard
    match EventStream.parse "click{100, 50}" with
    | .ok (.selector sel) =>
      decide (sel.throttleParams.throttle = 100) &&
      decide (sel.throttleParams.debounce = 50)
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

-- Merge bracket syntax returns unsupported error.
#guard
    match EventStream.parse "[click, keydown]" with
    | .error (.unsupportedSyntax _) => true
    | _ => false

/-! ## 19. StreamOutput helpers -/

-- StreamOutput.events extracts raw events.
#guard
    let trace : EventTrace Unit := ⟨[mkClick 100, mkClick 200]⟩
    let stream : EventStream String := .selector { eventType := .pointer .click }
    let out := evalStream stream trace trivialFilter
    out.events.length == 2

-- StreamOutput.empty has no deliveries.
#guard
    (StreamOutput.empty Unit).length == 0

end Silmaril.Formats.VegaLite.Events.Tests
