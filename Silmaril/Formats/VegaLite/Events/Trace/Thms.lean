module

import Silmaril.Formats.VegaLite.Events.Trace.Defs

/-! # Trace semantics properties

Structural theorems about the pure trace evaluation model for Vega
event streams.

## Properties

1. **Selector matching determinism:** selector matching is a pure
   function (no hidden state).
2. **Embedding–projection agreement:** the round-trip through
   `SelectionDefExt.ofSimple` and `.toSimple` is the identity.
3. **Selection state:** initial states are empty.
4. **Throttle/debounce identity:** zero or negative windows are the identity.

## Open goals (Task namespace)

The following are stated but proved with `sorry` on this branch,
per AGENTS.md conventions:
- `filter_preserves_order`: filtering preserves timestamp ordering
- `evalStream_empty`: empty trace yields empty result for all stream forms
- `applyThrottle_subsequence`: throttle produces a subsequence
- `applyDebounce_subsequence`: debounce produces a subsequence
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

/-! ## Embedding–projection agreement -/

/-- The embedding–projection round trip is the identity on the simple model. -/
theorem embedding_projection_id {F : Type} (simple : Silmaril.Formats.VegaLite.SelectionDef F) :
    (SelectionDefExt.ofSimple simple).toSimple = simple :=
  SelectionDefExt.roundtrip_simple simple

/-- The projection–embedding round trip preserves the simple view:
for any extended definition, projecting and re-embedding yields
an extended definition whose simple projection matches. -/
theorem projection_embedding_simple_agree {F : Type} (ext : SelectionDefExt F) :
    (SelectionDefExt.ofSimple ext.toSimple).toSimple = ext.toSimple := by
  simp [SelectionDefExt.ofSimple, SelectionDefExt.toSimple]

/-! ## Selection state properties -/

/-- Initial point selection is empty. -/
theorem PointSelectionState.initial_isEmpty :
    PointSelectionState.initial.isEmpty = true := rfl

/-- Initial interval selection is empty. -/
theorem IntervalSelectionState.initial_isEmpty :
    IntervalSelectionState.initial.isEmpty = true := rfl

/-- Initial selection state is empty regardless of type. -/
theorem SelectionState.initial_isEmpty (ty : Silmaril.Formats.VegaLite.SelectionType) :
    (SelectionState.initial ty).isEmpty = true := by
  cases ty <;> simp [SelectionState.initial, SelectionState.isEmpty,
    PointSelectionState.isEmpty, IntervalSelectionState.isEmpty,
    PointSelectionState.initial, IntervalSelectionState.initial]

/-! ## Throttle window semantics -/

/-- With a zero window, throttle is the identity. -/
theorem applyThrottle_zero {P : Type} (events : List (RawEvent P)) :
    applyThrottle events 0 = events := by
  simp [applyThrottle]

/-- With a zero window, debounce is the identity. -/
theorem applyDebounce_zero {P : Type} (events : List (RawEvent P)) :
    applyDebounce events 0 = events := by
  simp [applyDebounce]

/-- With a negative window, throttle is the identity. -/
theorem applyThrottle_neg {P : Type} (events : List (RawEvent P)) (w : Int) (hw : w ≤ 0) :
    applyThrottle events w = events := by
  simp only [applyThrottle]
  split <;> [rfl; omega]

/-- With a negative window, debounce is the identity. -/
theorem applyDebounce_neg {P : Type} (events : List (RawEvent P)) (w : Int) (hw : w ≤ 0) :
    applyDebounce events w = events := by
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

/-- Evaluating any stream against the empty trace yields no events. -/
def evalStream_empty : Prop :=
  ∀ (P : Type) (stream : EventStream String) (evalFilter : String → RawEvent P → Bool),
    evalStream stream (EventTrace.empty (P := P)) evalFilter = []

/-- Throttle produces a subsequence of its input. -/
def applyThrottle_subsequence : Prop :=
  ∀ (P : Type) (events : List (RawEvent P)) (window : Int),
    ∀ evt ∈ applyThrottle events window, evt ∈ events

/-- Debounce produces a subsequence of its input. -/
def applyDebounce_subsequence : Prop :=
  ∀ (P : Type) (events : List (RawEvent P)) (window : Int),
    ∀ evt ∈ applyDebounce events window, evt ∈ events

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
    evalStream stream (EventTrace.empty (P := P)) evalFilter = [] :=
  h P stream evalFilter

end Silmaril.Formats.VegaLite.Events.Trace
