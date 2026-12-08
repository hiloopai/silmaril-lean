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

/-- Mark type filter for event streams.
The `any` variant represents the `"*"` wildcard from Vega v5.30.0's
`DEFAULT_MARKS` in `vega-event-selector`, matching any mark type. -/
inductive MarkTypeFilter where
  | arc | area | group | image | line | path | rect | rule
  | shape | symbol | text | trail
  /-- Wildcard `*`: matches any mark type.  Vega v5.30.0
  `vega-event-selector/src/event-selector.js` supports `*:click` etc. -/
  | any
  deriving DecidableEq, Repr

mutual
/-- Common stream modifiers shared by the `event`, `derived`, and
`merge` constructors of `EventStream`.

Defined in a `mutual` block with `EventStream` because the `between`
field references `EventStream`.  Default values are omitted from the
mutual constructors — Lean 4's kernel cannot apply `optParam` to
fields whose type involves the enclosing inductive through nested
containers like `Option (List T)`.  Use `EventStreamModifiers.empty`
and the convenience constructors below instead. -/
inductive EventStreamModifiers where
  | mk (between : Option (List EventStream))
       (consume : Option Bool)
       (debounce : Option Nat)
       (throttle : Option Nat)
       (filter : List String)
       (markname : Option String)
       (marktype : Option MarkTypeFilter)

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

Default values are omitted from the mutual constructors to avoid a
Lean 4 kernel limitation with `optParam` and nested container types.
Use `EventStream.ofType` and other convenience constructors below. -/
inductive EventStream where
  | event (type : EventType)
          (source : Option EventSource)
          (modifiers : EventStreamModifiers)
  | derived (inner : EventStream)
            (modifiers : EventStreamModifiers)
  | merge (streams : List EventStream)
          (modifiers : EventStreamModifiers)
  | shorthand (expr : String)
end

/-- Default modifiers: no between bracket, no consume/debounce/throttle,
no filters, no mark name or type filter. -/
def EventStreamModifiers.empty : EventStreamModifiers :=
  .mk none none none none [] none none

/-- Construct an event stream from just an event type, with optional
source and default (empty) modifiers. -/
def EventStream.ofType (type : EventType) (source : Option EventSource := none) : EventStream :=
  .event type source .empty

/-- Construct a derived stream with default modifiers. -/
def EventStream.ofDerived (inner : EventStream) : EventStream :=
  .derived inner .empty

/-- Construct a merged stream with default modifiers. -/
def EventStream.ofMerge (streams : List EventStream) : EventStream :=
  .merge streams .empty

/-- Shorthand event stream from a string expression. -/
def EventStream.ofString (s : String) : EventStream :=
  match EventType.ofWireString? s with
  | some ty => .ofType ty
  | none => .shorthand s

/-- An event stream reference: either a structured stream or `false`
to disable the event entirely (used for `clear`).

VL v5.21.0 `selection.ts`: the `on`/`clear` properties accept
`Stream | string` (always a stream reference) or specific `false`
for disable.  The schema does not define `true` as a valid value;
`true` in user JSON is a schema violation that must not be silently
converted to disabled (that would suppress the selection entirely). -/
inductive EventStreamOrDisabled where
  | stream (s : EventStream)
  | disabled

/-- Convert a `Bool` to `EventStreamOrDisabled`.
- `false` → `.disabled` (standard: explicitly disable the event)
- `true` → typed error (VL v5.21.0 schema violation: `true` is not
  a valid event stream value; use the selection-type-specific default
  or omit the property) -/
def EventStreamOrDisabled.ofBool : Bool → Except String EventStreamOrDisabled
  | false => .ok .disabled
  | true => .error "EventStreamOrDisabled: `true` is not a valid event \
      stream value in VL v5.21.0; use the type-specific default stream \
      or omit the property"

/-- The default click event stream. -/
def defaultClick : EventStream := .ofType .click

/-- The default dblclick event stream (used for `clear`). -/
def defaultDblClick : EventStream := .ofType .dblclick

/-- The default mouseover event stream (used for point `on`). -/
def defaultMouseover : EventStream := .ofType .mouseover

/-- The default pointer event for interval selections (mousedown). -/
def defaultMousedown : EventStream := .ofType .mousedown

end Silmaril.Formats.VegaLite.Event
