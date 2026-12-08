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

/-- Common stream modifiers shared by all three stream forms.
Expression filters are carried as opaque strings (Vega expression
syntax is not parsed).

Parametrized over the stream type `S` to break the mutual dependency:
`StreamModifiers S` is defined before `Stream`, then `Stream`
instantiates it as `StreamModifiers Stream` (a standard Lean 4 nested
inductive pattern). -/
structure StreamModifiers (S : Type) where
  /-- Bracket streams: the event fires only while between the two
  bracketing streams' most recent events. -/
  between : Option (List S) := none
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
  deriving Repr

/-- A Vega event stream.  Three forms following the v5 schema:
- `event`: a base DOM/Vega event with a type and optional source
- `derived`: wraps another stream with additional modifiers
- `merge`: merges several streams into one
- `shorthand`: the compact string notation (e.g. `"click"`,
  `"rect:mouseover[event.shiftKey]"`)

The shorthand form preserves string event-stream expressions used in
VL selection `on`/`clear` properties.  Parsing shorthands into
structured `event`/`derived`/`merge` forms is a separate concern (the
Vega runtime does it; this formalization does not claim to). -/
inductive Stream where
  | event (type : EventType)
          (source : Option EventSource := none)
          (modifiers : StreamModifiers Stream)
  | derived (inner : Stream)
            (modifiers : StreamModifiers Stream)
  | merge (streams : List Stream)
          (modifiers : StreamModifiers Stream)
  | shorthand (expr : String)
  deriving Repr

/-- Default (empty) stream modifiers.  Defined after `Stream` to avoid
the Lean 4 nested-inductive default-value kernel limitation. -/
def Stream.noMods : StreamModifiers Stream :=
  { between := none, consume := none, debounce := none, throttle := none,
    filter := [], markname := none, marktype := none }

/-- Convenience: simple event stream with no modifiers. -/
def Stream.simple (type : EventType) (source : Option EventSource := none) : Stream :=
  .event type source Stream.noMods

/-- Shorthand event stream from a string expression. -/
def Stream.ofString (s : String) : Stream :=
  match EventType.ofWireString? s with
  | some ty => .simple ty
  | none => .shorthand s

/-- An event stream reference: either a structured stream or `false`
to disable the event entirely (used for `clear`). -/
inductive StreamOrDisabled where
  | stream (s : Stream)
  | disabled
  deriving Repr

/-- Convert a `Bool` to `StreamOrDisabled`. `false` → `.disabled`;
`true` is not a valid stream (VL does not use `true` for event streams). -/
def StreamOrDisabled.ofBool : Bool → StreamOrDisabled
  | false => .disabled
  | true => .disabled  -- `true` is non-standard; treat as disabled

/-- The default click event stream. -/
def defaultClick : Stream := .simple .click

/-- The default dblclick event stream (used for `clear`). -/
def defaultDblClick : Stream := .simple .dblclick

/-- The default mouseover event stream (used for point `on`). -/
def defaultMouseover : Stream := .simple .mouseover

/-- The default pointer event for interval selections (mousedown). -/
def defaultMousedown : Stream := .simple .mousedown

end Silmaril.Formats.VegaLite.Event
