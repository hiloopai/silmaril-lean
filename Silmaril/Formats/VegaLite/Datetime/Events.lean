module

public import Silmaril.Formats.VegaLite.Datetime.Defs

/-! # Vega event stream grammar and selection conditions

This module formalizes the Vega event stream grammar and selection
conditions for Vega-Lite v5. The event stream grammar is the
specification language for `on`, `clear`, and other event-driven
parameters in selection definitions.

## Design

Vega-Lite's selection system delegates to Vega's event stream grammar
(§ <https://vega.github.io/vega/docs/event-streams/>). This module
captures the grammar as a typed AST:

1. **Event types** (`VegaEventType`): the DOM/pointer/keyboard events
   that Vega can observe.
2. **Event stream** (`EventStream`): the recursive grammar of event
   stream selectors, including source scoping, filtering, throttling,
   and composition.
3. **Selection condition** (`SelectionCondition`): the `condition`
   property on channel definitions that references a named selection.
4. **Full selection definition** (`SelectionDefFull`): extends the
   existing `SelectionDef` with event stream bindings.

## Relationship to existing types

The existing `Silmaril.Formats.VegaLite.SelectionDef` captures the
*structural* selection definition (name, type, fields). This module
adds the *behavioral* layer: event streams that drive the selection,
and conditional encoding that reacts to selection state.

The simpler model (`SelectionDef`) embeds into the richer model
(`SelectionDefFull`) via `SelectionDefFull.ofSimple`, and the richer
model projects back via `SelectionDefFull.toSimple`. These are proved
to form a section-retraction pair.

## Explicit non-claims

This module does **not** model:
- Event evaluation semantics (how events fire in a browser)
- Selection state machines (how selections accumulate state)
- Scale binding (pan/zoom via selection-driven scales)
- Signal propagation between views

Event streams are purely syntactic: they describe *what* to listen for,
not *how* the runtime processes events. The conditional encoding types
the `condition` property without evaluating it against live state.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Datetime

open Silmaril.Formats.VegaLite
open Silmaril.Formats.Json

/-! ## Vega event types

§ <https://vega.github.io/vega/docs/event-streams/>

Vega supports standard DOM event types. This enumeration covers the
event types relevant to visualization interaction. -/

/-- DOM/browser event types that Vega can observe. -/
inductive VegaEventType where
  /-- Mouse click. -/
  | click
  /-- Mouse double-click. -/
  | dblclick
  /-- Mouse button pressed. -/
  | mousedown
  /-- Mouse button released. -/
  | mouseup
  /-- Mouse moved. -/
  | mousemove
  /-- Mouse entered element. -/
  | mouseover
  /-- Mouse left element. -/
  | mouseout
  /-- Pointer down (unified input). -/
  | pointerdown
  /-- Pointer up (unified input). -/
  | pointerup
  /-- Pointer moved (unified input). -/
  | pointermove
  /-- Pointer entered element (unified input). -/
  | pointerover
  /-- Pointer left element (unified input). -/
  | pointerout
  /-- Drag entered element. -/
  | dragenter
  /-- Drag left element. -/
  | dragleave
  /-- Drag over element. -/
  | dragover
  /-- Touch started. -/
  | touchstart
  /-- Touch moved. -/
  | touchmove
  /-- Touch ended. -/
  | touchend
  /-- Mouse wheel / scroll. -/
  | wheel
  /-- Key pressed down. -/
  | keydown
  /-- Key released. -/
  | keyup
  /-- Key pressed (deprecated but still supported). -/
  | keypress
  /-- Timer event (Vega-specific). -/
  | timer
  deriving DecidableEq, Repr

/-- The wire string name for a Vega event type. -/
def VegaEventType.toWireString : VegaEventType → String
  | .click => "click" | .dblclick => "dblclick"
  | .mousedown => "mousedown" | .mouseup => "mouseup"
  | .mousemove => "mousemove" | .mouseover => "mouseover"
  | .mouseout => "mouseout"
  | .pointerdown => "pointerdown" | .pointerup => "pointerup"
  | .pointermove => "pointermove" | .pointerover => "pointerover"
  | .pointerout => "pointerout"
  | .dragenter => "dragenter" | .dragleave => "dragleave"
  | .dragover => "dragover"
  | .touchstart => "touchstart" | .touchmove => "touchmove"
  | .touchend => "touchend"
  | .wheel => "wheel"
  | .keydown => "keydown" | .keyup => "keyup" | .keypress => "keypress"
  | .timer => "timer"

/-- Whether the event type is a pointer/touch event (as opposed to keyboard). -/
def VegaEventType.isPointerEvent : VegaEventType → Bool
  | .click | .dblclick | .mousedown | .mouseup | .mousemove
  | .mouseover | .mouseout | .pointerdown | .pointerup | .pointermove
  | .pointerover | .pointerout | .dragenter | .dragleave | .dragover
  | .touchstart | .touchmove | .touchend | .wheel => true
  | .keydown | .keyup | .keypress | .timer => false

/-- Whether the event type is a keyboard event. -/
def VegaEventType.isKeyboardEvent : VegaEventType → Bool
  | .keydown | .keyup | .keypress => true
  | _ => false

/-! ## Event stream grammar

The event stream grammar is the selector language for Vega event
handling. A stream names an event type, optionally scoped to a source
(mark name or CSS selector), filtered by an expression, and composed
with other streams via merge, between, throttle, and debounce. -/

/-- A filter expression in an event stream.

Vega event filters are JavaScript expressions evaluated in the event
context. This formalization treats them as opaque strings (matching the
VL approach to expression strings in `Transform.calculate`). -/
structure EventFilter where
  /-- The filter expression string (e.g. `"event.shiftKey"`). -/
  expr : String
  deriving DecidableEq, Repr

/-- Mark type as event source scope. -/
inductive EventSource where
  /-- Events on a specific mark type. -/
  | mark (markType : Mark)
  /-- Events scoped by a CSS selector string. -/
  | selector (css : String)
  /-- Events on the view (global scope, the default). -/
  | view
  deriving DecidableEq, Repr

/-- The Vega event stream grammar.

§ <https://vega.github.io/vega/docs/event-streams/>

This recursive AST captures the full event stream selector language:
event types with optional source and filter, composition via merge,
time-window via between, and rate control via throttle and debounce. -/
inductive EventStream where
  /-- A single event type, optionally scoped and filtered.
  Corresponds to: `"click"`, `"rect:mouseover"`,
  `"mousemove[event.buttons]"`. -/
  | event (type : VegaEventType) (source : EventSource := .view)
          (filter : Option EventFilter := none)
  /-- Merge multiple streams: fires when any child fires.
  Corresponds to: `"[mousedown, touchstart]"`. -/
  | merge (streams : List EventStream)
  /-- Between: fires for the middle stream only while between start
  and stop events. Corresponds to: `"[mousedown, mouseup] > mousemove"`. -/
  | between (start stop : EventStream) (middle : EventStream)
  /-- Throttle: limit the rate of events to at most one per `ms`
  milliseconds. Corresponds to: `"mousemove{100}"`. -/
  | throttle (stream : EventStream) (ms : Nat)
  /-- Debounce: delay until `ms` milliseconds of inactivity.
  Corresponds to: `"keyup{200}"` with debounce semantics. -/
  | debounce (stream : EventStream) (ms : Nat)
  deriving Repr

/-! ## Selection conditions

VL v5 `condition` on channel definitions allows encoding values that
depend on selection state. A condition references a named parameter
(selection) and provides either an encoding override or a constant value.

§ <https://vega.github.io/vega-lite/docs/condition.html> -/

/-- A selection test: a boolean predicate over selection state.

The simplest form references a named selection parameter: the test
is true when the datum is included in the selection. More complex
forms use VL expression syntax (opaque string). -/
inductive SelectionTest (F : Type) where
  /-- Test whether the datum is in the named selection. -/
  | param (name : String)
  /-- Test a VL expression string (opaque; not parsed). -/
  | expr (expression : String)
  /-- Conjunction of tests. -/
  | and (left right : SelectionTest F)
  /-- Disjunction of tests. -/
  | or (left right : SelectionTest F)
  /-- Negation. -/
  | not (test : SelectionTest F)
  deriving Repr

/-- A conditional value: either a full channel encoding or a constant. -/
inductive ConditionalValue (F Temporal : Type) where
  /-- Use an alternative encoding when the condition is true. -/
  | encoding (channel : ChannelDef F Temporal)
  /-- Use a constant value when the condition is true. -/
  | value (v : Scalar Decimal)
  deriving Repr

/-- A selection condition on a channel definition.

This carries a test predicate and the value to use when the test
is true. The "else" value is the base channel definition that the
condition decorates. -/
structure SelectionCondition (F Temporal : Type) where
  /-- The selection test predicate. -/
  test : SelectionTest F
  /-- The value when the test is true. -/
  thenValue : ConditionalValue F Temporal
  deriving Repr

/-- A channel definition with an optional selection condition.

This extends the base `ChannelDef` with a `condition` field.
When the condition is `none`, this is equivalent to a plain `ChannelDef`.
When present, the encoding switches based on selection state. -/
structure ConditionalChannelDef (F Temporal : Type) where
  /-- The base channel definition (used when condition is false or absent). -/
  base : ChannelDef F Temporal
  /-- Optional selection-driven condition. -/
  condition : Option (SelectionCondition F Temporal) := none
  deriving Repr

variable {F Temporal : Type} in
/-- Convert a plain channel def to a conditional one (no condition). -/
def ConditionalChannelDef.ofChannelDef (ch : ChannelDef F Temporal) :
    ConditionalChannelDef F Temporal :=
  { base := ch }

variable {F Temporal : Type} in
/-- Extract the base channel def, discarding the condition. -/
def ConditionalChannelDef.toChannelDef (cch : ConditionalChannelDef F Temporal) :
    ChannelDef F Temporal :=
  cch.base

variable {F Temporal : Type} in
/-- Embedding-projection round-trip: `toChannelDef ∘ ofChannelDef = id`. -/
theorem ConditionalChannelDef.roundtrip (ch : ChannelDef F Temporal) :
    (ConditionalChannelDef.ofChannelDef ch).toChannelDef = ch := by
  simp [ConditionalChannelDef.ofChannelDef, ConditionalChannelDef.toChannelDef]

/-! ## Full selection definition

The existing `SelectionDef` carries (name, type, fields). The full
definition adds event stream bindings, nearest-mark mode, toggle
expressions, and resolution strategy for multi-view selections.

§ <https://vega.github.io/vega-lite/docs/selection.html#selection-properties> -/

/-- Resolution strategy for selections in multi-view compositions. -/
inductive SelectionResolve where
  /-- Share the selection across all views (union). -/
  | global
  /-- Each view maintains its own selection. -/
  | union
  /-- Selection requires intersection across views. -/
  | intersect
  deriving DecidableEq, Repr

/-- Full selection definition with event stream bindings.

This extends `SelectionDef` with the behavioral parameters that
the existing simple model defers:
- `on`: event stream triggering the selection
- `clear`: event stream clearing the selection
- `nearest`: snap to nearest mark
- `toggle`: multi-select expression
- `resolve`: multi-view resolution strategy
- `encodings`: which encoding channels project the selection -/
structure SelectionDefFull (F : Type) where
  /-- Selection parameter name. -/
  name : String
  /-- Selection type: point or interval. -/
  select : SelectionType
  /-- Field projections (which data fields define the selection). -/
  fields : Option (List F) := none
  /-- Event stream that triggers the selection. Default depends on type:
  `click` for point, `mousedown` for interval. -/
  on : Option EventStream := none
  /-- Event stream that clears the selection. `none` means default
  (`dblclick` for point, `mouseup` for interval). -/
  clear : Option EventStream := none
  /-- Snap selection to nearest mark (point selections only). -/
  nearest : Bool := false
  /-- Multi-select expression (point selections only).
  `none` means no multi-select; `some expr` enables toggle with the
  given expression (e.g. `"event.shiftKey"`). -/
  toggle : Option String := none
  /-- Encoding channel projections. -/
  encodings : Option (List String) := none
  /-- Multi-view resolution strategy. -/
  resolve : SelectionResolve := .global
  deriving Repr

variable {F : Type} in
/-- Convert a simple `SelectionDef` to a full definition with defaults. -/
def SelectionDefFull.ofSimple (sd : SelectionDef F) : SelectionDefFull F :=
  { name := sd.name, select := sd.select, fields := sd.fields }

variable {F : Type} in
/-- Project a full definition back to the simple structural model. -/
def SelectionDefFull.toSimple (sdf : SelectionDefFull F) : SelectionDef F :=
  { name := sdf.name, select := sdf.select, fields := sdf.fields }

variable {F : Type} in
/-- Embedding-projection round-trip: `toSimple ∘ ofSimple = id`. -/
theorem SelectionDefFull.roundtrip (sd : SelectionDef F) :
    (SelectionDefFull.ofSimple sd).toSimple = sd := by
  simp [SelectionDefFull.ofSimple, SelectionDefFull.toSimple]

variable {F : Type} in
/-- The simple model is a section of the full model: projecting
after embedding recovers the original. -/
theorem SelectionDefFull.section_retraction (sd : SelectionDef F) :
    (SelectionDefFull.ofSimple sd).toSimple = sd :=
  SelectionDefFull.roundtrip sd

/-! ## Event stream depth

The event stream grammar is recursive. The depth gives an upper bound
on nesting, useful for well-founded induction. -/

/-- The syntactic depth of an event stream. -/
def EventStream.depth : EventStream → Nat
  | .event .. => 0
  | .merge streams => 1 + (streams.map EventStream.depth).foldl max 0
  | .between start stop middle =>
    1 + max (start.depth) (max stop.depth middle.depth)
  | .throttle s _ => 1 + s.depth
  | .debounce s _ => 1 + s.depth

/-- A single event has depth 0. -/
theorem EventStream.depth_event (t : VegaEventType) (src : EventSource) (f : Option EventFilter) :
    (EventStream.event t src f).depth = 0 := by
  simp [EventStream.depth]

/-- Throttle adds exactly 1 to the depth. -/
theorem EventStream.depth_throttle (s : EventStream) (ms : Nat) :
    (EventStream.throttle s ms).depth = 1 + s.depth := by
  simp [EventStream.depth]

/-! ## Default event streams for selection types

VL v5 assigns default event streams based on selection type when
the user doesn't specify an explicit `on` property. -/

/-- The default trigger event stream for a selection type.
Point selections default to click; interval selections default to
mousedown (starting a drag). -/
def SelectionType.defaultOn : SelectionType → EventStream
  | .point => .event .click
  | .interval => .event .mousedown

/-- The default clear event stream for a selection type.
Point selections clear on double-click; interval selections clear
on mouse-up (ending a drag) or escape key. -/
def SelectionType.defaultClear : SelectionType → EventStream
  | .point => .event .dblclick
  | .interval => .merge [.event .mouseup, .event .keyup .view
      (some ⟨"event.key === 'Escape'"⟩)]

variable {F : Type} in
/-- Resolve the trigger event stream: use explicit `on` or the default. -/
def SelectionDefFull.resolvedOn (sdf : SelectionDefFull F) : EventStream :=
  sdf.on.getD (SelectionType.defaultOn sdf.select)

variable {F : Type} in
/-- Resolve the clear event stream: use explicit `clear` or the default. -/
def SelectionDefFull.resolvedClear (sdf : SelectionDefFull F) : EventStream :=
  sdf.clear.getD (SelectionType.defaultClear sdf.select)

/-! ## Event stream queries -/

/-- Collect all leaf event types referenced by an event stream. -/
def EventStream.eventTypes : EventStream → List VegaEventType
  | .event t .. => [t]
  | .merge streams => streams.flatMap EventStream.eventTypes
  | .between start stop middle =>
    start.eventTypes ++ stop.eventTypes ++ middle.eventTypes
  | .throttle s _ => s.eventTypes
  | .debounce s _ => s.eventTypes

/-- Whether an event stream references any keyboard events. -/
def EventStream.usesKeyboard (s : EventStream) : Bool :=
  s.eventTypes.any VegaEventType.isKeyboardEvent

/-- Whether an event stream references any pointer/touch events. -/
def EventStream.usesPointer (s : EventStream) : Bool :=
  s.eventTypes.any VegaEventType.isPointerEvent

end Silmaril.Formats.VegaLite.Datetime
