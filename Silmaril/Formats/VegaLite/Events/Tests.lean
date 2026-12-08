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
7. Gate state transitions

Each test constructs concrete traces and evaluates streams against them,
verifying the expected output.

## Proof discipline

Tests that involve only inductive matching and structure field access
use `example ... := rfl` (kernel-verified).  Tests that involve:
- `evalStream` (well-founded recursion, not kernel-reducible)
- `EventSelector.print` with numeric `toString` (`Nat.repr` is `@[extern]`)
- `generateTimerEvents` (fuel-based iteration)

use `#guard` (interpreter-verified at elaboration time).

## Payload model

Tests use `Unit` as the event payload (no event-specific data needed
for the structural tests).  Production use would carry mouse coordinates,
key codes, etc.

## Datetime bridge

Timestamps use `DatetimeInterop.Nanoseconds`.  Test values are constructed
as epoch milliseconds × 1_000_000 for readability.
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

/-! ## 5. Stream evaluation: throttle -/

/-- Throttle with 150ms window suppresses the second click (at 200ms, within
150ms of the first at 100ms) but allows the third (at 300ms). -/
example :
    let events : List (RawEvent Unit) := [mkClick 100, mkClick 200, mkClick 300]
    let throttled := applyThrottle events (150 * 1000000)
    throttled.length = 2 := rfl

/-- Zero throttle window is the identity. -/
example :
    let events := [mkClick 100, mkClick 200]
    applyThrottle events 0 = events := rfl

/-! ## 6. Stream evaluation: debounce -/

/-- Debounce with 150ms window: event at 100ms is suppressed (next at 200ms
is within 150ms), event at 200ms passes (next at 400ms is 200ms away > 150ms),
event at 400ms passes (last in list). -/
example :
    let events := [mkClick 100, mkClick 200, mkClick 400]
    let debounced := applyDebounce events (150 * 1000000)
    debounced.length = 2 := rfl

/-! ## 7. Stream evaluation: between/gate -/

-- Between mousedown and mouseup, mousemove events pass through.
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
    -- Interval 500ms in a 0–1000ms span: events at 0, 500, 1000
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

/-- Simple selection → extended → simple is the identity. -/
example :
    let simple : Silmaril.Formats.VegaLite.SelectionDef String :=
      { name := "brush", select := .interval, fields := some ["x", "y"] }
    (SelectionDefExt.ofSimple simple).toSimple = simple := rfl

/-- Extended selection → simple → extended preserves simple fields. -/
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
    -- Structural identity: the combined condition is what we constructed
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

/-! ## 15. Selection state machine -/

/-- Initial selection state is empty. -/
example : (SelectionState.initial .point).isEmpty = true := rfl
example : (SelectionState.initial .interval).isEmpty = true := rfl

end Silmaril.Formats.VegaLite.Events.Tests
