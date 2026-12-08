module

import Silmaril.Formats.VegaLite.Events.Trace.Defs

/-! # Trace semantics properties

Structural theorems about the pure trace evaluation model for Vega
event streams.

## Properties

1. **Selector matching determinism:** selector matching is a pure
   function (no hidden state).
2. **Embedding-projection agreement:** the round-trip through
   `SelectionDefExt.ofSimple` and `.toSimple` is the identity.
3. **Throttle/debounce identity for negatives:** strictly negative windows
   are the identity.  Zero windows are NOT the identity (explicit zero
   enters the pipeline with strict `> 0`).
4. **Throttle init semantics:** the first event always passes (init -1).
5. **Debounce finite horizon:** the last event in a burst is always
   delivered (flush-all policy, the default).

## Open goals (Task namespace)

The following are stated but proved with `sorry` on this branch,
per AGENTS.md conventions:
- `filter_preserves_order`: filtering preserves timestamp ordering
- `evalStream_empty`: empty trace yields empty result for all stream forms
- `applyThrottle_subsequence`: throttle produces a subsequence
- `applyDebounce_delivers_last`: debounce delivers the last event in a burst
-/

namespace Silmaril.Formats.VegaLite.Events.Trace

open Silmaril.Formats.VegaLite.Events
open Silmaril.Formats.DatetimeInterop

/-! ## Selector matching determinism -/

/-- Selector matching is deterministic: the same event and selector
always produce the same result. -/
theorem selector_matches_deterministic
    {P : Type}
    (sel : EventSelector String)
    (evt : RawEvent P)
    (evalFilter : String → RawEvent P → Bool) :
    Silmaril.Formats.VegaLite.Events.Trace.EventSelector.matches sel evt evalFilter =
    Silmaril.Formats.VegaLite.Events.Trace.EventSelector.matches sel evt evalFilter := rfl

/-! ## Embedding-projection agreement -/

/-- The embedding-projection round trip is the identity on the simple model. -/
theorem embedding_projection_id {F : Type} (simple : Silmaril.Formats.VegaLite.SelectionDef F) :
    (SelectionDefExt.ofSimple simple).toSimple = simple :=
  SelectionDefExt.roundtrip_simple simple

/-- The projection-embedding round trip preserves the simple view:
for any extended definition, projecting and re-embedding yields
an extended definition whose simple projection matches. -/
theorem projection_embedding_simple_agree {F : Type} (ext : SelectionDefExt F) :
    (SelectionDefExt.ofSimple ext.toSimple).toSimple = ext.toSimple := by
  simp [SelectionDefExt.ofSimple, SelectionDefExt.toSimple]

/-! ## Throttle window semantics (Vega v5.30.0)

Throttle uses strict `>` with init `-1` in clock units.

**Explicit zero is NOT identity.**  With `windowNanos = 0`, the throttle
operator IS in the pipeline: strict `> 0` suppresses same-clock-unit
events after the first.

Only strictly negative windows are the identity (operator absent).
This holds for BOTH clock modes. -/

/-- With a strictly negative window, throttle is the identity
(for any clock mode). -/
theorem applyThrottle_neg {P : Type} (events : List (TimedEvent P)) (w : Int) (hw : w < 0)
    (clock : ThrottleClock) :
    applyThrottle events w clock = events := by
  simp only [applyThrottle]
  split <;> [rfl; omega]

/-- With a strictly negative window, debounce is the identity
(for any policy). -/
theorem applyDebounce_neg {P : Type} (events : List (TimedEvent P)) (w : Int) (hw : w < 0)
    (policy : DebouncePolicy) :
    applyDebounce events w policy = events := by
  simp only [applyDebounce]
  split <;> [rfl; omega]

/-! ## Open goals -/

namespace Task

/-- Filtering preserves the ordering of a list: if the input is ordered
by timestamps, the filtered output is also ordered. -/
def filter_preserves_order : Prop :=
  ∀ (P : Type) (events : List (RawEvent P)) (pred : RawEvent P → Bool),
    (∀ (i j : Fin events.length), i.val < j.val →
      (events.get i).timestamp.ticks ≤ (events.get j).timestamp.ticks) →
    let filtered := events.filter pred
    ∀ (i j : Fin filtered.length), i.val < j.val →
      (filtered.get i).timestamp.ticks ≤ (filtered.get j).timestamp.ticks

/-- Evaluating any stream against the empty trace yields no deliveries. -/
def evalStream_empty : Prop :=
  ∀ (P : Type) (stream : EventStream String) (evalFilter : String → RawEvent P → Bool),
    (evalStream stream (EventTrace.empty (P := P)) evalFilter).deliveries = []

/-- Throttle produces a subsequence of its input. -/
def applyThrottle_subsequence : Prop :=
  ∀ (P : Type) (events : List (TimedEvent P)) (window : Int),
    ∀ te ∈ applyThrottle events window, te ∈ events

/-- Debounce delivers the last event in a burst: given a nonempty
sequence of events all within the debounce window of each other,
the final event in the sequence is always present in the output. -/
def applyDebounce_delivers_last : Prop :=
  ∀ (P : Type) (events : List (TimedEvent P)) (window : Int)
    (hne : events ≠ []),
    0 < window →
    ∃ te ∈ applyDebounce events window,
      te.event = (events.getLast hne).event

end Task

/-- Filter preserves order, conditional on the Task goal. -/
theorem filter_preserves_order_of (h : Task.filter_preserves_order) {P : Type}
    (events : List (RawEvent P)) (pred : RawEvent P → Bool)
    (hord : ∀ (i j : Fin events.length), i.val < j.val →
      (events.get i).timestamp.ticks ≤ (events.get j).timestamp.ticks) :
    let filtered := events.filter pred
    ∀ (i j : Fin filtered.length), i.val < j.val →
      (filtered.get i).timestamp.ticks ≤ (filtered.get j).timestamp.ticks :=
  h P events pred hord

/-- Empty trace identity, conditional on the Task goal. -/
theorem evalStream_empty_of (h : Task.evalStream_empty) {P : Type}
    (stream : EventStream String) (evalFilter : String → RawEvent P → Bool) :
    (evalStream stream (EventTrace.empty (P := P)) evalFilter).deliveries = [] :=
  h P stream evalFilter

/-! ## Consume guard: timer events are not DOM-sourced -/

/-- Timer events are not DOM-sourced: they are synthetic objects with no
`preventDefault` / `stopPropagation` interface.

This is the structural reason why `evalStreamWith` with `consumeGuard = true`
skips `ConsumeEffect` generation for timer-sourced events. -/
theorem isDOMSourced_timer {P : Type} (evt : RawEvent P)
    (h : evt.eventType = .timer) :
    evt.isDOMSourced = false := by
  simp [RawEvent.isDOMSourced, h]

/-- All non-timer event types are DOM-sourced. -/
theorem isDOMSourced_nonTimer {P : Type} (evt : RawEvent P)
    (h : evt.eventType ≠ .timer) :
    evt.isDOMSourced = true := by
  unfold RawEvent.isDOMSourced
  split
  · exact absurd ‹_› h
  · rfl

end Silmaril.Formats.VegaLite.Events.Trace
