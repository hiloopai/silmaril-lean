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
Matches Vega's mark type strings.  The `any` variant represents the
`"*"` wildcard from Vega v5.30.0's `DEFAULT_MARKS`, matching any mark. -/
inductive MarkType where
  | arc | area | group | image | line | path | rect
  | rule | shape | symbol | text | trail
  /-- Wildcard `*`: matches any mark type. -/
  | any
  deriving DecidableEq, Repr

/-- The Vega mark type string. -/
def MarkType.toVegaString : MarkType → String
  | .arc => "arc" | .area => "area" | .group => "group"
  | .image => "image" | .line => "line" | .path => "path"
  | .rect => "rect" | .rule => "rule" | .shape => "shape"
  | .symbol => "symbol" | .text => "text" | .trail => "trail"
  | .any => "*"

/-- Parse a Vega mark type string.  `"*"` is the wildcard. -/
def MarkType.ofVegaString? (s : String) : Option MarkType :=
  match s with
  | "arc" => some .arc | "area" => some .area | "group" => some .group
  | "image" => some .image | "line" => some .line | "path" => some .path
  | "rect" => some .rect | "rule" => some .rule | "shape" => some .shape
  | "symbol" => some .symbol | "text" => some .text | "trail" => some .trail
  | "*" => some .any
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
Our formalization stores them as `Option Nat` (milliseconds) and provides a
bridge to `DatetimeInterop.Nanoseconds` for trace evaluation.

**No-modifier vs explicit zero.**  `none` means "not specified" (identity —
the operator is absent from the pipeline).  `some 0` means the user wrote
`{0}` or `{0, 0}`: the operator IS in the pipeline and uses strict `> 0`,
which suppresses same-clock-unit events after the first.

**Clock projection.**  Vega's throttle compares `Date.now()` timestamps
in integer **milliseconds**.  The trace evaluator (`applyThrottle`) defaults
to `ThrottleClock.millisecond`, which quantizes nanosecond delivery times
to ms before comparison.  A `.nanosecond` mode is available as a simpler
model that agrees when all timestamps are ms-aligned but diverges at
sub-ms boundaries (see `ThrottleClock` in `Trace.Defs`).

**Init `-1`.**  Vega initialises `lastEmitTime = -1` in milliseconds.
The trace model's init is `-1` in the clock's own unit: `-1` ms for
`.millisecond` mode, `-1` ns for `.nanosecond` mode.  These are NOT
the same physical instant (`-1 ms = -1 000 000 ns ≠ -1 ns`), but both
serve the same purpose: ensuring the first event passes when its
delivery time is ≥ 0 and the window is ≥ 0, since `t − (−1) = t + 1 > 0`
when `t ≥ 0`.

**Debounce clock.**  `applyDebounce` currently operates in raw nanoseconds.
Millisecond quantization for debounce is a remaining limitation; in
practice `setTimeout` has ms precision, so sub-ms timestamps may produce
slightly different deadline timing.  See `ThrottleClock` doc. -/

/-- Throttle/debounce parameters for an event stream.
- `throttle (some ms)`: emit at most once per `ms` milliseconds
  (`some 0` = explicit throttle with strict `> 0`)
- `debounce (some ms)`: emit only after `ms` milliseconds of quiet
  (`some 0` = explicit scheduled callback at delay 0)
- `none`: no modifier (identity; operator absent from pipeline) -/
structure ThrottleParams where
  /-- Minimum inter-event interval in milliseconds (throttle).
  `none` = not specified (identity).  `some 0` = explicit strict-`>0`. -/
  throttle : Option Nat := none
  /-- Quiet period in milliseconds before emitting (debounce).
  `none` = not specified (identity).  `some 0` = explicit scheduled callback. -/
  debounce : Option Nat := none
  deriving DecidableEq, Repr

/-- Convert a throttle interval from milliseconds to nanoseconds
for bridge to `DatetimeInterop.Nanoseconds`.  Returns `none` when
no throttle is specified (the operator is absent). -/
def ThrottleParams.throttleNanos (p : ThrottleParams) : Option Int :=
  p.throttle.map (fun n => (n : Int) * 1000000)

/-- Convert a debounce interval from milliseconds to nanoseconds.
Returns `none` when no debounce is specified. -/
def ThrottleParams.debounceNanos (p : ThrottleParams) : Option Int :=
  p.debounce.map (fun n => (n : Int) * 1000000)

/-- Whether any rate-limiting is specified (including explicit zero). -/
def ThrottleParams.isActive (p : ThrottleParams) : Bool :=
  p.throttle.isSome || p.debounce.isSome

/-- The string form `{throttle, debounce}` used in the event selector grammar.
`none` produces no suffix.  `some 0` prints `{0}`. -/
def ThrottleParams.toSelectorSuffix (p : ThrottleParams) : String :=
  match p.throttle, p.debounce with
  | some t, some d => "{" ++ toString t ++ ", " ++ toString d ++ "}"
  | some t, none   => "{" ++ toString t ++ "}"
  | none,   some d => "{0, " ++ toString d ++ "}"
  | none,   none   => ""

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

/-! ## Event selector string parser

A checked parser for the Vega event selector string grammar.  The parser
covers the common selector forms and returns typed errors for unsupported
or malformed input.  The full Vega grammar (from `vega-event-selector`)
includes features not yet handled; those return `unsupportedSyntax` with
a description of the unrecognized form.

### Supported grammar

```
stream      ::= merge | between | selector
merge       ::= '[' stream (',' stream)* ']'
between     ::= '[' stream ',' stream ']' '>' stream
selector    ::= source? eventType filter* throttle? consume?
source      ::= 'window:' | name ':' | '@' name ':'
eventType   ::= pointer | keyboard | touch | drag | 'wheel' | ...
filter      ::= '[' expr ']'
throttle    ::= '{' nat (',' nat)? '}'
consume     ::= '!'  (trailing, after throttle)
```

### Typed errors

`SelectorParseError` enumerates the failure modes with enough context
for tooling to report them precisely. -/

/-- Errors from parsing an event selector string.  Each variant carries
enough context for tooling to report the failure precisely. -/
inductive SelectorParseError where
  /-- The input string was empty. -/
  | emptyInput
  /-- An event type name was not recognized. -/
  | unknownEventType (s : String)
  /-- An unexpected character was encountered at the given position. -/
  | unexpectedChar (c : Char) (pos : Nat)
  /-- A bracket `[` was opened but never closed. -/
  | unterminatedBracket (pos : Nat)
  /-- A brace `{` was opened but never closed. -/
  | unterminatedBrace (pos : Nat)
  /-- A throttle/debounce value was not a valid natural number. -/
  | invalidThrottleValue (s : String)
  /-- A syntactic form that the parser does not yet handle. -/
  | unsupportedSyntax (description : String)
  deriving DecidableEq, Repr

/-- Parse result for event streams. -/
abbrev SelectorParseResult := Except SelectorParseError (EventStream String)

/-- Get the character at a byte position in an ASCII string.
Returns the space character if out of bounds. -/
def SelectorParser.charAt (s : String) (pos : Nat) : Char :=
  if pos < s.utf8ByteSize then String.Pos.Raw.get s ⟨pos⟩ else ' '

/-- Strip leading and trailing ASCII spaces from a string. -/
def SelectorParser.strip (s : String) : String :=
  String.ofList ((s.toList.dropWhile (· == ' ')).reverse.dropWhile (· == ' ') |>.reverse)

/-- Skip whitespace starting at the given byte position. -/
def SelectorParser.skipWs (s : String) (pos : Nat) : Nat :=
  if _h : pos < s.utf8ByteSize then
    if SelectorParser.charAt s pos == ' '
    then SelectorParser.skipWs s (pos + 1) else pos
  else pos
termination_by s.utf8ByteSize - pos

/-- Collect characters satisfying a predicate from the given byte position. -/
def SelectorParser.takeWhile (s : String) (pos : Nat) (pred : Char → Bool) : String × Nat :=
  go s pos pred ""
where
  go (s : String) (pos : Nat) (pred : Char → Bool) (acc : String) : String × Nat :=
    if _h : pos < s.utf8ByteSize then
      let c := SelectorParser.charAt s pos
      if pred c then go s (pos + 1) pred (acc.push c)
      else (acc, pos)
    else (acc, pos)
  termination_by s.utf8ByteSize - pos

/-- Check if a character is valid in an identifier (alphanumeric, underscore, hyphen). -/
def SelectorParser.isIdentChar (c : Char) : Bool :=
  c.isAlpha || c.isDigit || c == '_' || c == '-'

/-- Parse a natural number from a string (ignoring surrounding spaces). -/
def SelectorParser.parseNat? (s : String) : Option Nat :=
  let chars := s.toList.filter (· != ' ')
  let s' := String.ofList chars
  if s'.isEmpty then none
  else if s'.all Char.isDigit then some s'.toNat!
  else none

/-- Find the matching close bracket `]` accounting for nesting. -/
def SelectorParser.findClose (s : String) (pos : Nat) (depth : Nat) : Option Nat :=
  if _h : pos < s.utf8ByteSize then
    let c := SelectorParser.charAt s pos
    if c == ']' then
      if depth ≤ 1 then some pos
      else SelectorParser.findClose s (pos + 1) (depth - 1)
    else if c == '[' then SelectorParser.findClose s (pos + 1) (depth + 1)
    else SelectorParser.findClose s (pos + 1) depth
  else none
termination_by s.utf8ByteSize - pos

/-- Find the matching close brace `}`. -/
def SelectorParser.findBrace (s : String) (pos : Nat) : Option Nat :=
  if _h : pos < s.utf8ByteSize then
    if SelectorParser.charAt s pos == '}' then some pos
    else SelectorParser.findBrace s (pos + 1)
  else none
termination_by s.utf8ByteSize - pos

/-- Parse a source prefix from an event selector string.
Returns `(source?, eventTypeStart)`. -/
def SelectorParser.parseSource (s : String) (pos : Nat) :
    Except SelectorParseError (Option EventSource × Nat) :=
  let pos := SelectorParser.skipWs s pos
  if pos < s.utf8ByteSize then
    let c := SelectorParser.charAt s pos
    if c == '@' then
      let (name, pos') := SelectorParser.takeWhile s (pos + 1) SelectorParser.isIdentChar
      if name.isEmpty then
        .error (.unexpectedChar '@' pos)
      else if pos' < s.utf8ByteSize then
        if SelectorParser.charAt s pos' == ':' then
          .ok (some (.markName name), pos' + 1)
        else
          .error (.unexpectedChar (SelectorParser.charAt s pos') pos')
      else
        .error (.unexpectedChar '@' pos)
    else
      -- Vega v5.30.0 also allows `*:` as a mark-type source prefix.
      if c == '*' then
        if pos + 1 < s.utf8ByteSize && SelectorParser.charAt s (pos + 1) == ':' then
          .ok (some (.markType .any), pos + 2)
        else
          .ok (none, pos)
      else
      let (word, wordEnd) := SelectorParser.takeWhile s pos SelectorParser.isIdentChar
      if wordEnd < s.utf8ByteSize then
        if SelectorParser.charAt s wordEnd == ':' then
          -- Check: window, known mark type, or named scope.
          let src := if word == "window" then EventSource.window
                     else match MarkType.ofVegaString? word with
                       | some mt => EventSource.markType mt
                       | none => EventSource.scope word
          .ok (some src, wordEnd + 1)
        else
          .ok (none, pos)
      else
        .ok (none, pos)
  else
    .ok (none, pos)

/-- Parse bracket-delimited filter expressions.
Returns `(filters, posAfterFilters)`. -/
def SelectorParser.parseFilters (s : String) (pos : Nat) (acc : List String) :
    Except SelectorParseError (List String × Nat) :=
  if _hb : s.utf8ByteSize ≤ pos then .ok (acc, pos)
  else
    let pos' := SelectorParser.skipWs s pos
    if pos' < s.utf8ByteSize then
      if SelectorParser.charAt s pos' == '[' then
        match SelectorParser.findClose s (pos' + 1) 1 with
        | none => .error (.unterminatedBracket pos')
        | some cp =>
          if _hcp : cp + 1 ≤ pos then .ok (acc, pos')
          else
            let expr := SelectorParser.strip (String.Pos.Raw.extract s ⟨pos' + 1⟩ ⟨cp⟩)
            SelectorParser.parseFilters s (cp + 1) (acc ++ [expr])
      else .ok (acc, pos')
    else .ok (acc, pos')
termination_by s.utf8ByteSize - pos
decreasing_by omega

/-- Parse throttle/debounce parameters in braces: `{throttle}` or `{throttle, debounce}`. -/
def SelectorParser.parseThrottle (s : String) (pos : Nat) :
    Except SelectorParseError (ThrottleParams × Nat) :=
  let pos := SelectorParser.skipWs s pos
  if pos < s.utf8ByteSize then
    if SelectorParser.charAt s pos == '{' then
      match SelectorParser.findBrace s (pos + 1) with
      | none => .error (.unterminatedBrace pos)
      | some ci =>
        let inner := SelectorParser.strip (String.Pos.Raw.extract s ⟨pos + 1⟩ ⟨ci⟩)
        let parts := inner.splitOn ","
        match parts with
        | [t] =>
          match SelectorParser.parseNat? t with
          | some n => .ok ({ throttle := some n : ThrottleParams }, ci + 1)
          | none => .error (.invalidThrottleValue t)
        | [t, d] =>
          match SelectorParser.parseNat? t, SelectorParser.parseNat? d with
          | some tn, some dn =>
            .ok ({ throttle := some tn, debounce := some dn : ThrottleParams }, ci + 1)
          | none, _ => .error (.invalidThrottleValue t)
          | _, none => .error (.invalidThrottleValue d)
        | _ => .error (.invalidThrottleValue inner)
    else
      .ok (({} : ThrottleParams), pos)
  else
    .ok (({} : ThrottleParams), pos)

/-- Parse a single event selector (no merge/between).
Handles: `source?eventType[filter]*{throttle,debounce}?` -/
def SelectorParser.parseSingleSelector (s : String) (pos : Nat) :
    Except SelectorParseError (EventSelector String × Nat) := do
  let (source, pos) ← SelectorParser.parseSource s pos
  let pos := SelectorParser.skipWs s pos
  let (tyStr, pos) := SelectorParser.takeWhile s pos SelectorParser.isIdentChar
  if tyStr.isEmpty then
    if pos < s.utf8ByteSize then
      throw (.unexpectedChar (SelectorParser.charAt s pos) pos)
    else
      throw .emptyInput
  let eventType ← match EventType.ofEventString? tyStr with
    | some ty => pure ty
    | none => throw (.unknownEventType tyStr)
  let (filters, pos) ← SelectorParser.parseFilters s pos []
  let (throttleParams, pos) ← SelectorParser.parseThrottle s pos
  let pos := SelectorParser.skipWs s pos
  let (consume, pos) := if pos < s.utf8ByteSize then
    if SelectorParser.charAt s pos == '!' then (true, pos + 1)
    else (false, pos)
  else (false, pos)
  return ({ eventType, source, filter := filters,
            throttleParams, consume }, pos)

/-- Split a string range on top-level commas (not inside nested `[...]`).
Returns `(start, end)` byte positions of each segment within the range. -/
def SelectorParser.splitTopLevel (s : String) (startPos endPos : Nat) : List (Nat × Nat) :=
  go s startPos endPos 0 startPos []
where
  go (s : String) (pos endPos depth segStart : Nat)
     (acc : List (Nat × Nat)) : List (Nat × Nat) :=
    if _h : pos < endPos then
      let c := SelectorParser.charAt s pos
      if c == '[' then go s (pos + 1) endPos (depth + 1) segStart acc
      else if c == ']' then go s (pos + 1) endPos (depth - 1) segStart acc
      else if c == ',' && depth == 0 then
        go s (pos + 1) endPos depth (pos + 1) (acc ++ [(segStart, pos)])
      else go s (pos + 1) endPos depth segStart acc
    else acc ++ [(segStart, endPos)]
  termination_by endPos - pos

/-- Fuel-bounded recursive parser for event selector strings with bracket
support.  The fuel prevents non-termination for pathological inputs; it
is set to the input string length by `EventStream.parse`, which is always
sufficient since each recursive call operates on a strict substring. -/
def EventStream.parseAux (fuel : Nat) (input : String) : SelectorParseResult := do
  match fuel with
  | 0 => throw (.unsupportedSyntax "parse recursion depth exceeded")
  | fuel + 1 =>
    let s := SelectorParser.strip input
    if s.isEmpty then throw SelectorParseError.emptyInput
    if SelectorParser.charAt s 0 == '[' then
      -- Bracket form: merge or between
      match SelectorParser.findClose s 1 1 with
      | none => throw (.unterminatedBracket 0)
      | some closePos =>
        -- Split contents on top-level commas
        let segments := SelectorParser.splitTopLevel s 1 closePos
        -- Parse each segment recursively
        let streams ← segments.mapM fun (start, stop) =>
          let sub := SelectorParser.strip (String.Pos.Raw.extract s ⟨start⟩ ⟨stop⟩)
          EventStream.parseAux fuel sub
        -- After ], check for ` > stream` (between form)
        let afterClose := SelectorParser.skipWs s (closePos + 1)
        if afterClose < s.utf8ByteSize && SelectorParser.charAt s afterClose == '>' then
          match streams with
          | [startStream, endStream] =>
            let innerSub := SelectorParser.strip
              (String.Pos.Raw.extract s ⟨afterClose + 1⟩ ⟨s.utf8ByteSize⟩)
            if innerSub.isEmpty then throw SelectorParseError.emptyInput
            else if SelectorParser.charAt innerSub 0 == '[' then
              -- Bracket inner: parse recursively (no modifiers to hoist)
              let innerStream ← EventStream.parseAux fuel innerSub
              return .between startStream endStream innerStream
            else
              -- Single selector: hoist modifiers OUTSIDE between to match
              -- Vega v5.30.0 stream.js pipeline order:
              --   source → between → filter → throttle → debounce → consume
              -- The base selector goes inside between; throttle/debounce/consume
              -- wrap the between from outside.
              let (sel, selEnd) ← SelectorParser.parseSingleSelector innerSub 0
              let selEnd := SelectorParser.skipWs innerSub selEnd
              if selEnd < innerSub.utf8ByteSize then
                throw (.unexpectedChar (SelectorParser.charAt innerSub selEnd) selEnd)
              let baseSel : EventSelector String :=
                { sel with throttleParams := {}, consume := false }
              let stream := EventStream.between startStream endStream (.selector baseSel)
              let stream := if sel.throttleParams.isActive then
                EventStream.throttleStream stream sel.throttleParams
              else stream
              let stream := if sel.consume then
                EventStream.consumeStream stream
              else stream
              return stream
          | _ => throw (.unsupportedSyntax
              "between requires exactly [start, end] > stream")
        else if afterClose < s.utf8ByteSize then
          throw (.unexpectedChar (SelectorParser.charAt s afterClose) afterClose)
        else
          return .merge streams
    else
      -- Single selector
      let (sel, endPos) ← SelectorParser.parseSingleSelector s 0
      let endPos := SelectorParser.skipWs s endPos
      if endPos < s.utf8ByteSize then
        throw (.unexpectedChar (SelectorParser.charAt s endPos) endPos)
      -- Build pipeline: selector → throttle/debounce → consume
      -- (Vega v5.30.0 stream.js order: source(filter) → between → filter
      -- → throttle → debounce → consume)
      let baseSel : EventSelector String :=
        { sel with throttleParams := {}, consume := false }
      let stream : EventStream String := .selector baseSel
      let stream := if sel.throttleParams.isActive then
        EventStream.throttleStream stream sel.throttleParams
      else stream
      let stream := if sel.consume then
        EventStream.consumeStream stream
      else stream
      return stream

/-- Parse a Vega event selector string into an `EventStream`.

Supported forms:
- `eventType` (e.g., `click`, `keydown`)
- `source:eventType` (e.g., `window:keydown`)
- `@markname:eventType` (e.g., `@points:click`)
- `stream[filter]` with multiple filters
- `stream{throttle}` or `stream{throttle, debounce}`
- `stream!` (consume: `preventDefault` + `stopPropagation`)
- `[stream, stream, ...]` (merge)
- `[start, end] > stream` (between/gate)

Bracket-aware recursive parsing: commas inside nested `[...]` do not
split the outer level.  Between requires exactly two elements before `>`.

Returns typed errors for malformed or unsupported input.  Signal and
timer streams use the object form only and cannot be parsed from strings. -/
def EventStream.parse (input : String) : SelectorParseResult :=
  EventStream.parseAux (input.utf8ByteSize + 1) input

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
