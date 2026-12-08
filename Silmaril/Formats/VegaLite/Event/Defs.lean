module

public import Silmaril.Formats.VegaLite.Defs

/-! # Vega event stream grammar

Typed abstract syntax for the Vega event stream grammar, following
<https://vega.github.io/vega/docs/event-streams/> and the
Vega-Lite v5.21.0 JSON schema.

## Event stream forms

Vega-Lite's selection parameters delegate to Vega's three-form event
stream grammar:

1. **EventStream** — a base DOM/Vega event with an event type and
   optional source, mark filter, between bracket, debounce/throttle,
   and expression filters.
2. **DerivedStream** — a named derived stream wrapping another stream.
3. **MergedStream** — a merge of several streams into one.

All three forms share common stream modifiers (`between`, `filter`,
`debounce`, `throttle`, `consume`, `markname`, `marktype`).

## Relationship to the simple model

The existing `SelectionDef` in `VegaLite.Defs` is a *simple* model
that records only `name`, `select`, and `fields`.  These event types
provide the *rich* model.  The companion `VegaLite.Selection.Defs`
module relates the two via `restrict` / `lift` morphisms.

## Explicit non-claims

This formalization types the event stream *grammar* (the JSON AST
alternative to shorthand string notation).  It does not model DOM
event dispatch, browser event propagation, or Vega signal evaluation.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Event

/-- DOM and Vega event types from the v5.21.0 schema `EventType` enum.
24 event types covering pointer, keyboard, drag, touch, and timer. -/
inductive EventType where
  | click | dblclick
  | dragenter | dragleave | dragover
  | keydown | keypress | keyup
  | mousedown | mousemove | mouseout | mouseover | mouseup | mousewheel
  | pointerdown | pointermove | pointerout | pointerover | pointerup
  | timer
  | touchend | touchmove | touchstart
  | wheel
  deriving DecidableEq, Repr

/-- The wire string for an event type. -/
def EventType.toWireString : EventType → String
  | .click => "click" | .dblclick => "dblclick"
  | .dragenter => "dragenter" | .dragleave => "dragleave"
  | .dragover => "dragover"
  | .keydown => "keydown" | .keypress => "keypress" | .keyup => "keyup"
  | .mousedown => "mousedown" | .mousemove => "mousemove"
  | .mouseout => "mouseout" | .mouseover => "mouseover"
  | .mouseup => "mouseup" | .mousewheel => "mousewheel"
  | .pointerdown => "pointerdown" | .pointermove => "pointermove"
  | .pointerout => "pointerout" | .pointerover => "pointerover"
  | .pointerup => "pointerup"
  | .timer => "timer"
  | .touchend => "touchend" | .touchmove => "touchmove"
  | .touchstart => "touchstart"
  | .wheel => "wheel"

/-- Parse an event type from a wire string.  Returns `none` for
unrecognized types (Vega allows custom window event strings, but those
are outside the core 24-type enum). -/
def EventType.ofWireString? : String → Option EventType
  | "click" => some .click | "dblclick" => some .dblclick
  | "dragenter" => some .dragenter | "dragleave" => some .dragleave
  | "dragover" => some .dragover
  | "keydown" => some .keydown | "keypress" => some .keypress
  | "keyup" => some .keyup
  | "mousedown" => some .mousedown | "mousemove" => some .mousemove
  | "mouseout" => some .mouseout | "mouseover" => some .mouseover
  | "mouseup" => some .mouseup | "mousewheel" => some .mousewheel
  | "pointerdown" => some .pointerdown | "pointermove" => some .pointermove
  | "pointerout" => some .pointerout | "pointerover" => some .pointerover
  | "pointerup" => some .pointerup
  | "timer" => some .timer
  | "touchend" => some .touchend | "touchmove" => some .touchmove
  | "touchstart" => some .touchstart
  | "wheel" => some .wheel
  | _ => none

/-- The source scope for an event stream.  VL v5 accepts `"view"` (the
Vega view element) and `"scope"` (the nearest group mark). -/
inductive EventSource where
  | view | scope
  deriving DecidableEq, Repr

/-- Mark type filter for event streams. -/
inductive MarkTypeFilter where
  | arc | area | group | image | line | path | rect | rule
  | shape | symbol | text | trail
  deriving DecidableEq, Repr

/-- A Vega event stream.  Three forms following the v5 schema:
- `event`: a base DOM/Vega event with a type and optional source
- `derived`: wraps another stream with additional modifiers
- `merge`: merges several streams into one
- `shorthand`: the compact string notation (e.g. `"click"`,
  `"rect:mouseover[event.shiftKey]"`)

The shorthand form preserves string event-stream expressions used in
VL selection `on`/`clear` properties.  Parsing shorthands into
structured `event`/`derived`/`merge` forms is a separate concern (the
Vega runtime does it; this formalization does not claim to).

Stream modifiers (`between`, `consume`, `debounce`, `throttle`, `filter`,
`markname`, `marktype`) are inlined as default-valued fields on each
constructor rather than factored into a parametric structure, because
Lean 4's kernel does not support custom parametric structures as nested
inductive containers.  The convenience `EventStreamModifiers` record
below provides a bundled view for encoding and other operations. -/
inductive EventStream where
  | event (type : EventType)
          (source : Option EventSource := none)
          (between : Option (List EventStream) := none)
          (consume : Option Bool := none)
          (debounce : Option Nat := none)
          (throttle : Option Nat := none)
          (filter : List String := [])
          (markname : Option String := none)
          (marktype : Option MarkTypeFilter := none)
  | derived (inner : EventStream)
            (between : Option (List EventStream) := none)
            (consume : Option Bool := none)
            (debounce : Option Nat := none)
            (throttle : Option Nat := none)
            (filter : List String := [])
            (markname : Option String := none)
            (marktype : Option MarkTypeFilter := none)
  | merge (streams : List EventStream)
          (between : Option (List EventStream) := none)
          (consume : Option Bool := none)
          (debounce : Option Nat := none)
          (throttle : Option Nat := none)
          (filter : List String := [])
          (markname : Option String := none)
          (marktype : Option MarkTypeFilter := none)
  | shorthand (expr : String)

/-- Convenience record bundling the modifier fields shared by the
`event`, `derived`, and `merge` constructors of `EventStream`.

Not used in the inductive definition itself — Lean 4's kernel does not
support custom parametric structures as nested inductive containers —
but useful for encoding and other operations that treat modifiers
uniformly. -/
structure EventStreamModifiers where
  /-- Bracket streams: the event fires only while between the two
  bracketing streams' most recent events. -/
  between : Option (List EventStream) := none
  /-- Whether the event's default action is consumed (prevented). -/
  consume : Option Bool := none
  /-- Debounce delay in milliseconds. -/
  debounce : Option Nat := none
  /-- Throttle interval in milliseconds. -/
  throttle : Option Nat := none
  /-- Opaque Vega expression filter(s).  All must evaluate to truthy
  for the event to pass. -/
  filter : List String := []
  /-- Mark name selector. -/
  markname : Option String := none
  /-- Mark type selector. -/
  marktype : Option MarkTypeFilter := none

/-- Extract the modifier fields from an event stream as a bundled record. -/
def EventStream.getModifiers : EventStream → EventStreamModifiers
  | .event _ _ between consume debounce throttle filter markname marktype =>
    ⟨between, consume, debounce, throttle, filter, markname, marktype⟩
  | .derived _ between consume debounce throttle filter markname marktype =>
    ⟨between, consume, debounce, throttle, filter, markname, marktype⟩
  | .merge _ between consume debounce throttle filter markname marktype =>
    ⟨between, consume, debounce, throttle, filter, markname, marktype⟩
  | .shorthand _ => {}

/-- Shorthand event stream from a string expression. -/
def EventStream.ofString (s : String) : EventStream :=
  match EventType.ofWireString? s with
  | some ty => .event ty
  | none => .shorthand s

/-- An event stream reference: either a structured stream or `false`
to disable the event entirely (used for `clear`). -/
inductive EventStreamOrDisabled where
  | stream (s : EventStream)
  | disabled

/-- Convert a `Bool` to `EventStreamOrDisabled`. `false` → `.disabled`;
`true` is not a valid stream (VL does not use `true` for event streams). -/
def EventStreamOrDisabled.ofBool : Bool → EventStreamOrDisabled
  | false => .disabled
  | true => .disabled  -- `true` is non-standard; treat as disabled

/-- The default click event stream. -/
def defaultClick : EventStream := .event .click

/-- The default dblclick event stream (used for `clear`). -/
def defaultDblClick : EventStream := .event .dblclick

/-- The default mouseover event stream (used for point `on`). -/
def defaultMouseover : EventStream := .event .mouseover

/-- The default pointer event for interval selections (mousedown). -/
def defaultMousedown : EventStream := .event .mousedown

end Silmaril.Formats.VegaLite.Event
