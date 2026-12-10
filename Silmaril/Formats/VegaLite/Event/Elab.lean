module

public import Silmaril.Formats.VegaLite.Event.Defs
public import Silmaril.Formats.VegaLite.Events.Defs

/-! # Event stream elaboration: wire → semantic

Maps the wire event grammar (`Event.EventType`, `Event.EventStream`,
`Event.EventStreamModifiers`) from `VegaLite.Event.Defs` into the
normalized semantic grammar (`Events.EventType`, `Events.EventStream`,
`Events.EventSelector`) from `VegaLite.Events.Defs`.

## Design

The wire model (`Event.*`) is the JSON AST surface syntax — a compact
mutual inductive with flat `EventType` and `EventStreamModifiers` on
each constructor.  The semantic model (`Events.*`) is a richer grammar
with hierarchical event types, decomposed stream combinators, and an
explicit pipeline order matching Vega v5.30.0's `stream.js`.

The elaborator is a total function returning `Except ElabError`:
- **Supported wire constructs** map to semantic equivalents.
- **Unsupported host-context constructs** (scope source) produce typed
  `ElabError` failures — no silent coercion to `false` or identity.
- **Shorthand strings** are delegated to `EventStream.parse` from
  `Events.Defs` with error wrapping.
- **Expression filters** are preserved as opaque strings.

## Typed failures

`ElabError` enumerates every failure mode.  The design **never pretends
unsupported expressions are false**: if a wire construct cannot be
faithfully elaborated, it fails with a typed error rather than silently
dropping the predicate.

## Scope

This module owns only the wire→semantic mapping.  It does NOT modify
`Event.Defs` or `Events.Defs`.  Selection, JSON encoding, and chart
files are untouched.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Event.Elab

open Silmaril.Formats.VegaLite.Event
open Silmaril.Formats.VegaLite.Events

/-! ## Typed elaboration errors -/

/-- Elaboration failure modes.  Each constructor carries enough context
to produce a diagnostic message; none silently drops a predicate. -/
inductive ElabError where
  /-- Wire event source cannot be mapped to a semantic source. -/
  | unsupportedSource (reason : String)
  /-- Between bracket is not a 2-element list. -/
  | malformedBetween (count : Nat) (reason : String)
  /-- Shorthand string failed to parse. -/
  | malformedShorthand (input : String) (reason : String)
  /-- A construct requires host context not available in pure elaboration. -/
  | unsupportedHostContext (construct : String) (reason : String)
  /-- Recursive elaboration of a sub-stream failed. -/
  | innerError (context : String) (inner : ElabError)
  deriving Repr

/-- Human-readable description of an elaboration error. -/
def ElabError.toString : ElabError → String
  | .unsupportedSource reason => s!"unsupported source: {reason}"
  | .malformedBetween count reason =>
    s!"malformed between bracket ({count} streams): {reason}"
  | .malformedShorthand input reason =>
    s!"malformed shorthand '{input}': {reason}"
  | .unsupportedHostContext construct reason =>
    s!"unsupported host context '{construct}': {reason}"
  | .innerError context inner => s!"{context}: {inner.toString}"

instance : ToString ElabError := ⟨ElabError.toString⟩

/-! ## Event type mapping -/

/-- Map a wire `Event.EventType` to a semantic `Events.EventType`.

All 24 wire types map successfully.  Wire `mousewheel` maps to
semantic `.wheel` (Vega alias for DOM `wheel`). -/
def elaborateEventType : Event.EventType → Events.EventType
  | .click => .pointer .click
  | .dblclick => .pointer .dblclick
  | .mousedown => .pointer .mousedown
  | .mousemove => .pointer .mousemove
  | .mouseout => .pointer .mouseout
  | .mouseover => .pointer .mouseover
  | .mouseup => .pointer .mouseup
  | .mousewheel => .wheel
  | .pointerdown => .pointer .pointerdown
  | .pointermove => .pointer .pointermove
  | .pointerout => .pointer .pointerout
  | .pointerover => .pointer .pointerover
  | .pointerup => .pointer .pointerup
  | .wheel => .wheel
  | .keydown => .keyboard .keydown
  | .keypress => .keyboard .keypress
  | .keyup => .keyboard .keyup
  | .dragenter => .drag .dragenter
  | .dragleave => .drag .dragleave
  | .dragover => .drag .dragover
  | .touchstart => .touch .touchstart
  | .touchend => .touch .touchend
  | .touchmove => .touch .touchmove
  | .timer => .timer

/-- Map a wire `Event.EventSource` to a semantic `Events.EventSource`.

- `view` → `.view`
- `scope` → error: requires host composition context. -/
def elaborateSource :
    Event.EventSource → Except ElabError Events.EventSource
  | .view => .ok .view
  | .scope => .error (.unsupportedHostContext "scope source"
      "wire 'scope' source requires host composition context; \
       use Events.EventSource.scope with an explicit name instead")

/-- Map a wire `Event.MarkTypeFilter` to a semantic `Events.MarkType`. -/
def elaborateMarkType : Event.MarkTypeFilter → Events.MarkType
  | .arc => .arc | .area => .area | .group => .group
  | .image => .image | .line => .line | .path => .path
  | .rect => .rect | .rule => .rule | .shape => .shape
  | .symbol => .symbol | .text => .text | .trail => .trail
  | .any => .any

/-! ## Modifier field accessors -/

/-- Extract throttle/debounce from wire modifiers. -/
def elaborateThrottleParams (mods : EventStreamModifiers) :
    Events.ThrottleParams :=
  match mods with
  | .mk _ _ debounce throttle _ _ _ =>
    { throttle := throttle, debounce := debounce }

/-- Extract the consume flag. -/
def elaborateConsume (mods : EventStreamModifiers) : Bool :=
  match mods with
  | .mk _ consume _ _ _ _ _ => consume == some true

/-- Extract expression filters. -/
def elaborateFilters (mods : EventStreamModifiers) : List String :=
  match mods with
  | .mk _ _ _ _ filter _ _ => filter

/-- Extract the mark name. -/
def elaborateMarkName (mods : EventStreamModifiers) : Option String :=
  match mods with
  | .mk _ _ _ _ _ markname _ => markname

/-- Extract the mark type filter. -/
def elaborateMarkTypeFilter (mods : EventStreamModifiers) :
    Option Events.MarkType :=
  match mods with
  | .mk _ _ _ _ _ _ marktype => marktype.map elaborateMarkType

/-- Apply non-recursive modifiers (filters, throttle, consume) to a
stream.  Between gating is NOT applied here because its sub-streams
require the recursive elaboration function. -/
def applyNonRecursiveModifiers
    (stream : Events.EventStream String)
    (mods : EventStreamModifiers) :
    Events.EventStream String :=
  -- Step 3: Expression filters
  let stream := (elaborateFilters mods).foldl
    (fun s f => Events.EventStream.filterStream s f) stream
  -- Step 4: Throttle / debounce
  let tp := elaborateThrottleParams mods
  let stream := if tp.isActive then
    Events.EventStream.throttleStream stream tp
  else stream
  -- Step 6: Consume
  let stream := if elaborateConsume mods then
    Events.EventStream.consumeStream stream
  else stream
  stream

/-! ## Stream elaboration

Maps wire `EventStream` to semantic `Events.EventStream String`,
applying modifiers in Vega v5.30.0 pipeline order:

1. Source matching (event type, source, mark filters, expression filters)
2. Between gating
3. Additional expression filters (from modifiers)
4. Throttle / debounce
5. Consume

Expression filters are preserved as opaque strings — NOT dropped or
treated as `false`. -/

/-- Elaborate a wire `Event.EventStream` to a semantic
`Events.EventStream String`.

Handles all four wire forms:
- `event`: maps type/source to selector, applies modifiers
- `derived`: elaborates inner, applies outer modifiers
- `merge`: elaborates all sub-streams, applies modifiers
- `shorthand`: delegates to `Events.EventStream.parse` -/
def elaborateStream :
    Event.EventStream → Except ElabError (Events.EventStream String)
  | .event type source mods => do
    let evtType := elaborateEventType type
    let evtSource ← match source with
      | some s => (elaborateSource s).map some
      | none => pure none
    let sel : Events.EventSelector String :=
      { eventType := evtType
        source := evtSource
        markname := elaborateMarkName mods
        marktype := elaborateMarkTypeFilter mods
        filter := elaborateFilters mods
        consume := false
        throttleParams := {} }
    let base := Events.EventStream.selector sel
    -- Step 2: Between gating (recursive on sub-streams in mods)
    let stream ← match mods with
      | .mk (some between) _ _ _ _ _ _ =>
        match between with
        | [startS, endS] => do
          let startSem ← (elaborateStream startS).mapError
            (ElabError.innerError "between start")
          let endSem ← (elaborateStream endS).mapError
            (ElabError.innerError "between end")
          pure (Events.EventStream.between startSem endSem base)
        | other =>
          Except.error (ElabError.malformedBetween other.length
            "between bracket must contain exactly 2 streams (start and end)")
      | _ => pure base
    -- Steps 3–6: Non-recursive modifiers
    pure (applyNonRecursiveModifiers stream mods)
  | .derived inner mods => do
    let innerSem ← (elaborateStream inner).mapError
      (ElabError.innerError "derived inner")
    -- Between on derived: same pattern
    let stream ← match mods with
      | .mk (some between) _ _ _ _ _ _ =>
        match between with
        | [startS, endS] => do
          let startSem ← (elaborateStream startS).mapError
            (ElabError.innerError "between start")
          let endSem ← (elaborateStream endS).mapError
            (ElabError.innerError "between end")
          pure (Events.EventStream.between startSem endSem innerSem)
        | other =>
          Except.error (ElabError.malformedBetween other.length
            "between bracket must contain exactly 2 streams (start and end)")
      | _ => pure innerSem
    pure (applyNonRecursiveModifiers stream mods)
  | .merge streams mods => do
    let semStreams ← streams.mapM (fun s =>
      (elaborateStream s).mapError (ElabError.innerError "merge element"))
    let base := Events.EventStream.merge semStreams
    -- Between on merge: same pattern
    let stream ← match mods with
      | .mk (some between) _ _ _ _ _ _ =>
        match between with
        | [startS, endS] => do
          let startSem ← (elaborateStream startS).mapError
            (ElabError.innerError "between start")
          let endSem ← (elaborateStream endS).mapError
            (ElabError.innerError "between end")
          pure (Events.EventStream.between startSem endSem base)
        | other =>
          Except.error (ElabError.malformedBetween other.length
            "between bracket must contain exactly 2 streams (start and end)")
      | _ => pure base
    pure (applyNonRecursiveModifiers stream mods)
  | .shorthand expr =>
    match Events.EventStream.parse expr with
    | .ok stream => .ok stream
    | .error e => .error (ElabError.malformedShorthand expr (reprStr e))
termination_by s => sizeOf s

/-! ## Default VL interval brush elaboration -/

/-- The VL v5 default interval brush event string. -/
def vlIntervalDefault : String :=
  "[pointerdown, window:pointerup] > window:pointermove!"

/-- Elaborate the VL v5 default interval brush to its semantic form.

The result matches the Vega v5.30.0 pipeline:
`consumeStream (between pointerdown window:pointerup
                       (selector window:pointermove))` -/
def elaborateVLIntervalDefault :
    Except ElabError (Events.EventStream String) :=
  elaborateStream (.shorthand vlIntervalDefault)

/-! ## Event type agreement -/

/-- For every wire event type (except the `mousewheel` alias),
elaboration produces a semantic type whose event string matches
the wire string.

This is the key agreement property: the wire→semantic mapping
preserves the DOM event type identity through the string
representation. -/
theorem elaborateEventType_wireString_agree
    (t : Event.EventType) (h : t ≠ .mousewheel) :
    (elaborateEventType t).toEventString = t.toWireString := by
  cases t <;> simp [elaborateEventType, Events.EventType.toEventString,
    Event.EventType.toWireString,
    Events.PointerEventType.toEventString,
    Events.KeyboardEventType.toEventString,
    Events.TouchEventType.toEventString,
    Events.DragEventType.toEventString] at *

/-- Wire `mousewheel` elaborates to semantic `.wheel`. -/
theorem elaborateEventType_mousewheel :
    elaborateEventType .mousewheel = Events.EventType.wheel := rfl

/-- Wire `mousewheel` and wire `wheel` elaborate to the same type. -/
theorem elaborateEventType_mousewheel_eq_wheel :
    elaborateEventType .mousewheel = elaborateEventType .wheel := rfl

end Silmaril.Formats.VegaLite.Event.Elab
