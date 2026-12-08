module

public import Silmaril.Formats.VegaLite.Datetime.Defs

/-! # Vega event stream grammar and event types

Typed abstract syntax for the Vega event stream system as used by
Vega-Lite v5.21.0, following the
[Vega event stream documentation](https://vega.github.io/vega/docs/event-streams/)
and the [`vega-event-selector`](https://github.com/vega/vega/tree/main/packages/vega-event-selector)
parser (v3.0.1).

## Scope

This module captures:
1. **Raw DOM/timer event types** as an enumeration matching the Vega runtime
2. **Event sources** (view, window, mark targeting, named scope)
3. **Event selector grammar** in both structured-object and string forms
4. **Event stream combinators**: source, merge, filter, between/gate, derive
5. **Stream modifiers**: consume, throttle, debounce
6. **Signal and scale references** where event streams can appear
7. **Selection conditions** as predicates over selection state

The grammar is parametric in the timestamp representation (`Timestamp`)
and filter expression representation (`Expr`).  The standard instantiation
uses `DatetimeInterop.Nanoseconds` for timestamps and opaque `String` for
filter expressions (Vega expression strings).

## Design: AST vs. runtime

The event stream grammar here is a **declarative specification**: it describes
*which* events a stream selects and *how* they are combined, filtered, and
throttled.  The pure **trace semantics** (evaluation of streams against ordered
event traces) live in `Events.Trace.Defs`.

**Host effects** (DOM event dispatch, timer scheduling, actual throttle clocks)
are explicitly separated: they appear as an `HostEffect` interpretation layer
that the pure trace model does not import.

## Pinned upstream

Vega v5.30.0 event stream grammar (the runtime underlying Vega-Lite v5.21.0).
The structured object form follows the Vega spec JSON schema; the string form
follows the `vega-event-selector` parser grammar.

## Explicit non-claims

- No DOM implementation or browser event dispatch model
- Filter expressions (`Expr`) are opaque strings; no Vega expression parser
- Timer scheduling is modeled as periodic injection, not real-time
- Keyboard event `key` / `code` matching is structural, not platform-specific
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Events

open Silmaril.Formats.VegaLite.Datetime

/-! ## DOM event types

Enumeration of DOM event types recognized by the Vega runtime.
§ <https://vega.github.io/vega/docs/event-streams/>

Grouped by input device family.  The names match the DOM `Event.type` string
exactly (lowercase). -/

/-- Pointer/mouse event types as dispatched by the DOM. -/
inductive PointerEventType where
  | mousedown | mouseup | click | dblclick
  | mousemove | mouseover | mouseout
  | mouseenter | mouseleave
  | pointerdown | pointerup | pointermove
  | pointerover | pointerout | pointerenter | pointerleave
  deriving DecidableEq, Repr

/-- The DOM event type string for a pointer event. -/
def PointerEventType.toEventString : PointerEventType → String
  | .mousedown => "mousedown" | .mouseup => "mouseup"
  | .click => "click" | .dblclick => "dblclick"
  | .mousemove => "mousemove" | .mouseover => "mouseover"
  | .mouseout => "mouseout" | .mouseenter => "mouseenter"
  | .mouseleave => "mouseleave"
  | .pointerdown => "pointerdown" | .pointerup => "pointerup"
  | .pointermove => "pointermove" | .pointerover => "pointerover"
  | .pointerout => "pointerout" | .pointerenter => "pointerenter"
  | .pointerleave => "pointerleave"

/-- Parse a DOM event string to a pointer event type. -/
def PointerEventType.ofEventString? (s : String) : Option PointerEventType :=
  match s with
  | "mousedown" => some .mousedown | "mouseup" => some .mouseup
  | "click" => some .click | "dblclick" => some .dblclick
  | "mousemove" => some .mousemove | "mouseover" => some .mouseover
  | "mouseout" => some .mouseout | "mouseenter" => some .mouseenter
  | "mouseleave" => some .mouseleave
  | "pointerdown" => some .pointerdown | "pointerup" => some .pointerup
  | "pointermove" => some .pointermove | "pointerover" => some .pointerover
  | "pointerout" => some .pointerout | "pointerenter" => some .pointerenter
  | "pointerleave" => some .pointerleave
  | _ => none

/-- Touch event types. -/
inductive TouchEventType where
  | touchstart | touchend | touchmove
  deriving DecidableEq, Repr

/-- The DOM event type string for a touch event. -/
def TouchEventType.toEventString : TouchEventType → String
  | .touchstart => "touchstart" | .touchend => "touchend"
  | .touchmove => "touchmove"

/-- Parse a DOM event string to a touch event type. -/
def TouchEventType.ofEventString? (s : String) : Option TouchEventType :=
  match s with
  | "touchstart" => some .touchstart | "touchend" => some .touchend
  | "touchmove" => some .touchmove | _ => none

/-- Keyboard event types. -/
inductive KeyboardEventType where
  | keydown | keyup | keypress
  deriving DecidableEq, Repr

/-- The DOM event type string for a keyboard event. -/
def KeyboardEventType.toEventString : KeyboardEventType → String
  | .keydown => "keydown" | .keyup => "keyup" | .keypress => "keypress"

/-- Parse a DOM event string to a keyboard event type. -/
def KeyboardEventType.ofEventString? (s : String) : Option KeyboardEventType :=
  match s with
  | "keydown" => some .keydown | "keyup" => some .keyup
  | "keypress" => some .keypress | _ => none

/-- Drag event types. -/
inductive DragEventType where
  | dragenter | dragleave | dragover | drop
  deriving DecidableEq, Repr

/-- The DOM event type string for a drag event. -/
def DragEventType.toEventString : DragEventType → String
  | .dragenter => "dragenter" | .dragleave => "dragleave"
  | .dragover => "dragover" | .drop => "drop"

/-- Parse a DOM event string to a drag event type. -/
def DragEventType.ofEventString? (s : String) : Option DragEventType :=
  match s with
  | "dragenter" => some .dragenter | "dragleave" => some .dragleave
  | "dragover" => some .dragover | "drop" => some .drop | _ => none

/-- Wheel event type. -/
inductive WheelEventType where
  | wheel
  deriving DecidableEq, Repr

/-- Input event types. -/
inductive InputEventType where
  | input
  deriving DecidableEq, Repr

/-- The unified event type covering all categories recognized by Vega. -/
inductive EventType where
  | pointer (ty : PointerEventType)
  | touch (ty : TouchEventType)
  | keyboard (ty : KeyboardEventType)
  | drag (ty : DragEventType)
  | wheel
  | input
  | timer
  /-- Window resize event. -/
  | resize
  deriving DecidableEq, Repr

/-- The DOM event type string for a unified event type.
Timer and resize are Vega-internal, not DOM events, but Vega
uses these strings in its event selector grammar. -/
def EventType.toEventString : EventType → String
  | .pointer ty => ty.toEventString
  | .touch ty => ty.toEventString
  | .keyboard ty => ty.toEventString
  | .drag ty => ty.toEventString
  | .wheel => "wheel"
  | .input => "input"
  | .timer => "timer"
  | .resize => "resize"

/-- Parse a DOM/Vega event string to a unified event type. -/
def EventType.ofEventString? (s : String) : Option EventType :=
  (PointerEventType.ofEventString? s |>.map .pointer) <|>
  (TouchEventType.ofEventString? s |>.map .touch) <|>
  (KeyboardEventType.ofEventString? s |>.map .keyboard) <|>
  (DragEventType.ofEventString? s |>.map .drag) <|>
  (match s with
   | "wheel" => some .wheel | "input" => some .input
   | "timer" => some .timer | "resize" => some .resize
   | _ => none)

/-! ## Event sources

Where events originate.  Vega dispatches events from:
- The **view** (the visualization canvas; default source)
- The **window** (the browser window, for keyboard/resize)
- A specific **mark** (by name, with `@markname:`)
- A named **scope** (view name in multi-view compositions)

§ <https://vega.github.io/vega/docs/event-streams/#source> -/

/-- Mark type names for mark targeting in event selectors.
Matches Vega's mark type strings. -/
inductive MarkType where
  | arc | area | group | image | line | path | rect
  | rule | shape | symbol | text | trail
  deriving DecidableEq, Repr

/-- The Vega mark type string. -/
def MarkType.toVegaString : MarkType → String
  | .arc => "arc" | .area => "area" | .group => "group"
  | .image => "image" | .line => "line" | .path => "path"
  | .rect => "rect" | .rule => "rule" | .shape => "shape"
  | .symbol => "symbol" | .text => "text" | .trail => "trail"

/-- Parse a Vega mark type string. -/
def MarkType.ofVegaString? (s : String) : Option MarkType :=
  match s with
  | "arc" => some .arc | "area" => some .area | "group" => some .group
  | "image" => some .image | "line" => some .line | "path" => some .path
  | "rect" => some .rect | "rule" => some .rule | "shape" => some .shape
  | "symbol" => some .symbol | "text" => some .text | "trail" => some .trail
  | _ => none

/-- The source of an event in the Vega event stream grammar.
§ <https://vega.github.io/vega/docs/event-streams/#types>

- `view`: events on the visualization canvas (default)
- `window`: events on the browser window
- `scope name`: events from a named sub-view in compositions
- `markName name`: events from a mark with the given name (`@name:`)
- `markType ty`: events on marks of a given type -/
inductive EventSource where
  | view
  | window
  | scope (name : String)
  | markName (name : String)
  | markType (ty : MarkType)
  deriving DecidableEq, Repr

/-- The event selector string prefix for a source. -/
def EventSource.toSelectorPrefix : EventSource → String
  | .view => ""  -- view is the default, no prefix
  | .window => "window:"
  | .scope name => name ++ ":"
  | .markName name => "@" ++ name ++ ":"
  | .markType ty => ty.toVegaString ++ ":"

/-! ## Throttle and debounce parameters

Stream modifiers that control event rate.
§ <https://vega.github.io/vega/docs/event-streams/#throttle>

**Datetime parametrization.** Throttle and debounce intervals are expressed
in milliseconds in the Vega runtime (JavaScript `Date.now()` precision).
Our formalization stores them as `Nat` (milliseconds) and provides a
bridge to `DatetimeInterop.Nanoseconds` for trace evaluation. -/

/-- Throttle/debounce parameters for an event stream.
- `throttle ms`: emit at most once per `ms` milliseconds
- `debounce ms`: emit only after `ms` milliseconds of quiet -/
structure ThrottleParams where
  /-- Minimum inter-event interval in milliseconds (throttle).
  Zero means no throttle. -/
  throttle : Nat := 0
  /-- Quiet period in milliseconds before emitting (debounce).
  Zero means no debounce. -/
  debounce : Nat := 0
  deriving DecidableEq, Repr

/-- Convert a throttle interval from milliseconds to nanoseconds
for bridge to `DatetimeInterop.Nanoseconds`. -/
def ThrottleParams.throttleNanos (p : ThrottleParams) : Int :=
  (p.throttle : Int) * 1000000

/-- Convert a debounce interval from milliseconds to nanoseconds. -/
def ThrottleParams.debounceNanos (p : ThrottleParams) : Int :=
  (p.debounce : Int) * 1000000

/-- Whether any rate-limiting is active. -/
def ThrottleParams.isActive (p : ThrottleParams) : Bool :=
  p.throttle > 0 || p.debounce > 0

/-- The string form `{throttle, debounce}` used in the event selector grammar.
Omits the debounce if zero. -/
def ThrottleParams.toSelectorSuffix (p : ThrottleParams) : String :=
  if p.debounce > 0 then
    "{" ++ toString p.throttle ++ ", " ++ toString p.debounce ++ "}"
  else if p.throttle > 0 then
    "{" ++ toString p.throttle ++ "}"
  else ""

/-! ## Event stream grammar

The core AST for Vega event streams.  This models both the
**structured object form** (JSON) and the **string selector form**,
with explicit parse/print for the string form.

§ <https://vega.github.io/vega/docs/event-streams/>

The type parameter `Expr` abstracts over filter expressions.
In the standard instantiation, `Expr = String` (opaque Vega
expression strings). -/

/-- A single event selector: a source, event type, optional filters,
and optional throttle/debounce.  This is the atomic unit of the
event stream grammar.

Corresponds to the string form: `source?eventType[filter]*{throttle,debounce}?`
and the object form: `{"type": ..., "source": ..., ...}`. -/
structure EventSelector (Expr : Type) where
  /-- The event type to listen for. -/
  eventType : EventType
  /-- Where events come from.  `none` means the default (view for DOM
  events, window for keyboard/resize). -/
  source : Option EventSource := none
  /-- Mark name filter: only events on this named mark. -/
  markname : Option String := none
  /-- Mark type filter: only events on marks of this type. -/
  marktype : Option MarkType := none
  /-- Expression filters: each must be truthy for the event to pass.
  String form: `[expr1][expr2]…`. -/
  filter : List Expr := []
  /-- Whether to call `event.preventDefault()` and `event.stopPropagation()`. -/
  consume : Bool := false
  /-- Rate-limiting parameters. -/
  throttleParams : ThrottleParams := {}
  deriving DecidableEq, Repr

/-- An event stream: the recursive combinator language.

§ <https://vega.github.io/vega/docs/event-streams/>

Streams combine basic event selectors with:
- **merge**: union of multiple streams
- **between**: gate a stream, emitting only between start/end events
- **filter**: apply additional expression filters
- **throttle/debounce**: rate-limit the stream
- **signal**: events driven by signal changes
- **timer**: periodic synthetic events -/
inductive EventStream (Expr : Type) where
  /-- A single event selector. -/
  | selector (sel : EventSelector Expr)
  /-- Merge (union) of multiple streams.
  String form: `[stream1, stream2, ...]`.
  Object form: `{"merge": [...]}`. -/
  | merge (streams : List (EventStream Expr))
  /-- Gate: emit events from `stream` only while between `start` and `end`.
  String form: `[start, end] > stream`.
  Object form: `{"between": [start, end], ...}` on the base stream. -/
  | between (start finish : EventStream Expr) (stream : EventStream Expr)
  /-- Apply additional expression filters to a stream.
  String form: `stream[expr]`.
  Object form: `{"filter": expr, ...}` on the base stream. -/
  | filterStream (stream : EventStream Expr) (filter : Expr)
  /-- Apply throttle/debounce to a stream. -/
  | throttleStream (stream : EventStream Expr) (params : ThrottleParams)
  /-- Consume modifier: prevent default and stop propagation. -/
  | consumeStream (stream : EventStream Expr)
  /-- Signal-driven stream: fires when a named signal changes.
  Object form: `{"signal": "signalName"}`. -/
  | signal (name : String)
  /-- Timer stream: fires periodically.
  Object form: `{"type": "timer", "throttle": ms}`.
  The interval is in milliseconds. -/
  | timerStream (intervalMs : Nat)
  deriving Repr

/-! ## Signal and scale references

Vega-Lite's selection parameters can be bound to signals and scales.
These references appear in event stream bindings and conditional
encoding.

§ <https://vega.github.io/vega/docs/signals/>
§ <https://vega.github.io/vega/docs/scales/> -/

/-- A reference to a Vega signal by name. -/
structure SignalRef where
  name : String
  deriving DecidableEq, Repr

/-- A reference to a Vega scale by name. -/
structure ScaleRef where
  name : String
  deriving DecidableEq, Repr

/-- A signal or scale reference that can appear in event bindings. -/
inductive BindingRef where
  | signalRef (ref : SignalRef)
  | scaleRef (ref : ScaleRef)
  deriving DecidableEq, Repr

/-! ## Selection conditions

Selection conditions are predicates over the state of a named selection
parameter.  They appear in conditional encodings and filter transforms.

§ <https://vega.github.io/vega-lite/docs/condition.html>

This is a simple structural model that does not evaluate conditions;
it captures the declarative grammar.  The full evaluation model
(point membership, interval containment) requires the trace-based
selection state machine in `Events.Trace`. -/

/-- A selection condition: a predicate that tests whether a datum
is within a named selection.

The simple model (from the existing `SelectionDef`) carries only the
selection name and type.  The full model adds event-driven state. -/
inductive SelectionCondition (F : Type) where
  /-- Test membership in a named selection.
  VL form: `{"param": "selectionName"}`. -/
  | param (name : String)
  /-- Negation of a selection condition. -/
  | not (cond : SelectionCondition F)
  /-- Conjunction of selection conditions. -/
  | and (left right : SelectionCondition F)
  /-- Disjunction of selection conditions. -/
  | or (left right : SelectionCondition F)
  /-- A field-based predicate applied alongside a selection.
  VL form: `{"param": "sel", "empty": false}`. -/
  | paramWithEmpty (name : String) (empty : Bool)
  deriving DecidableEq, Repr

/-! ## Selection definition with event binding

Extends the core `SelectionDef` from `VegaLite.Defs` with event stream
bindings, completing the declarative grammar.  The simple `SelectionDef`
model (name + type + fields) is recoverable via `SelectionDefExt.toSimple`.

§ <https://vega.github.io/vega-lite/docs/selection.html> -/

/-- Extended selection definition with event stream bindings. -/
structure SelectionDefExt (F : Type) where
  /-- Selection name. -/
  name : String
  /-- Selection type: point or interval. -/
  select : Silmaril.Formats.VegaLite.SelectionType
  /-- Projected fields. -/
  fields : Option (List F) := none
  /-- The event stream that drives this selection (`on`).
  `none` means the default (click for point, drag for interval). -/
  on : Option (EventStream String) := none
  /-- The event that clears the selection.
  `none` means the default; `some (EventStream ...)` overrides. -/
  clear : Option (EventStream String) := none
  /-- Projected encodings (channel names). -/
  encodings : Option (List String) := none
  /-- Toggle mode for point selections. -/
  toggle : Option String := none
  /-- Nearest point mode for point selections. -/
  nearest : Bool := false
  /-- Translate expression for interval selections. -/
  translate : Option String := none
  /-- Zoom expression for interval selections. -/
  zoom : Option String := none
  /-- Multi-view resolve strategy. -/
  resolve : Option Silmaril.Formats.VegaLite.ResolveMode := none
  deriving Repr

variable {F : Type} in
/-- Project an extended selection definition to the simple model,
forgetting event stream bindings.  This is the forgetful functor
from the full grammar to the structural-only model in `VegaLite.Defs`. -/
def SelectionDefExt.toSimple (ext : SelectionDefExt F) :
    Silmaril.Formats.VegaLite.SelectionDef F :=
  { name := ext.name, select := ext.select, fields := ext.fields }

variable {F : Type} in
/-- Embed a simple selection definition into the extended model
with default (none) event stream bindings. -/
def SelectionDefExt.ofSimple (simple : Silmaril.Formats.VegaLite.SelectionDef F) :
    SelectionDefExt F :=
  { name := simple.name, select := simple.select, fields := simple.fields }

/-! ## Conditional encoding

A channel definition with a selection condition, extending the
core `ChannelDef` from `VegaLite.Defs`.

§ <https://vega.github.io/vega-lite/docs/condition.html> -/

/-- A conditional encoding entry: a selection test with an encoding
to apply when the test passes.  The `else` encoding is the
surrounding `ChannelDef`. -/
structure ConditionalChannelDef (F Temporal : Type) where
  /-- The selection condition to test. -/
  test : SelectionCondition F
  /-- The encoding to apply when the condition is met. -/
  encoding : Silmaril.Formats.VegaLite.ChannelDef F Temporal
  deriving DecidableEq, Repr

/-! ## String form: print

Render an event selector to the Vega event selector string form.
This is the reverse of parsing; the printed string can be fed to
`vega-event-selector` to reconstruct the structured form.

**Partial coverage:** Print covers the core grammar (source + type +
filters + throttle).  Between and merge use the bracket form.
Signal and timer streams do not have a standard string selector
form in the upstream grammar (they use the object form only). -/

/-- Print a single event selector to its string form. -/
def EventSelector.print (sel : EventSelector String) : String :=
  let src := match sel.source with
    | some s => s.toSelectorPrefix
    | none =>
      match sel.markname with
      | some n => "@" ++ n ++ ":"
      | none =>
        match sel.marktype with
        | some t => t.toVegaString ++ ":"
        | none => ""
  let ty := sel.eventType.toEventString
  let filters := sel.filter.foldl (fun acc f => acc ++ "[" ++ f ++ "]") ""
  let throttle := sel.throttleParams.toSelectorSuffix
  src ++ ty ++ filters ++ throttle

/-! ## Upstream feature exclusions

The following Vega event stream features are **not** modeled in this
formalization, with reasons documented per feature.

| Feature | Upstream location | Reason for exclusion |
| --- | --- | --- |
| `prevent` on specific event phases | `vega-view/src/events.js` | Phase-level interception is a DOM runtime concern, not grammar |
| Touch gesture recognition | `vega-view/src/events.js` | Composite gesture model (pinch, swipe) is OS/browser-dependent |
| `view.addEventListener` imperative API | `vega-view/View.js` | Imperative API, not declarative grammar |
| Vega expression language evaluation | `vega-expression` | Filter expressions are opaque; full expression parser is out of scope |
| CSS selector event sources | Custom Vega extensions | Not in the pinned v5.30.0 grammar |
| Nested signal references in streams | `vega-parser` extensions | Structural nesting beyond one level is not in the selector grammar |
-/

end Silmaril.Formats.VegaLite.Events
