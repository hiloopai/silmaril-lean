module

public import Silmaril.Formats.VegaLite.Event.Defs

/-! # Rich selection parameters and simple/rich model relationship

This module extends the simple `SelectionDef` from `VegaLite.Defs`
with the full VL v5 selection parameter model: event bindings,
projection, resolve strategies, and input bindings.

## Two models

| Model | Type | Coverage |
|---|---|---|
| **Simple** | `SelectionDef F` | `name`, `select` (point/interval), `fields` |
| **Rich** | `Selection.Parameter F` | Full VL v5: event streams, encodings, resolve, bindings, toggle, nearest, translate, zoom, brush mark |

The simple model is retained for callers who do not need interactive
details.  The `restrict` and `lift` morphisms relate the two, with
`agreement` proving they produce the same result on the common fragment
(name, type, fields).

## Selection resolution

VL v5 `resolve` determines how selections combine across views:
- `global` — a single selection shared across all views (default for point)
- `union` — each view maintains its own selection, combined with OR
- `intersect` — each view maintains its own selection, combined with AND

## Explicit non-claims

This module types the selection *parameter declaration*.  It does not
model the runtime selection store, state transitions, or evaluation of
selection predicates against data tuples.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Selection

open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Event

/-- Selection resolution strategy for multi-view selections. -/
inductive SelectionResolve where
  | global | union | intersect
  deriving DecidableEq, Repr

/-- Encoding channels that can be projected for selection.
Matches VL v5 `SingleDefUnitChannel` (subset relevant to selection). -/
inductive SelectionChannel where
  | x | y | x2 | y2 | color | opacity | size | shape
  | strokeDash | strokeWidth | text
  deriving DecidableEq, Repr

/-- Input binding types for selection parameters.

VL v5 supports widget bindings (checkbox, radio, select, range, text input)
and direct DOM element bindings. -/
inductive InputBinding where
  | checkbox (debounce : Option Nat := none)
  | radio (options : List String) (labels : Option (List String) := none)
           (debounce : Option Nat := none)
  | select (options : List String) (labels : Option (List String) := none)
            (debounce : Option Nat := none)
  | range (min : Option Int := none) (max : Option Int := none)
           (step : Option Int := none) (debounce : Option Nat := none)
  | text (placeholder : Option String := none) (debounce : Option Nat := none)
  | direct (event : Option String := none) (debounce : Option Nat := none)
  deriving Repr

/-- A binding specification for a selection parameter. -/
inductive BindingSpec (F : Type) where
  /-- Bind to scale transforms (pan/zoom). -/
  | scales
  /-- Bind to a legend. -/
  | legend (stream : Option EventStream := none)
  /-- Bind a single input widget. -/
  | input (binding : InputBinding)
  /-- Bind fields to individual input widgets. -/
  | fields (bindings : List (F × InputBinding))
  -- Note: `deriving Repr` omitted because the `.legend` variant references
  -- `EventStream`, which is a mutual inductive without a `Repr` instance.

/-- Brush mark configuration for interval selections. -/
structure BrushConfig where
  fill : Option String := none
  /-- Fill opacity as a decimal in [0, 1]. VL v5.21.0 specifies a JSON
  number 0..1 (e.g. 0.25), NOT a percentage integer. -/
  fillOpacity : Option Silmaril.Formats.Json.Decimal := none
  stroke : Option String := none
  strokeWidth : Option Nat := none
  strokeDash : Option (List Nat) := none
  strokeDashOffset : Option Nat := none
  /-- Stroke opacity as a decimal in [0, 1]. -/
  strokeOpacity : Option Silmaril.Formats.Json.Decimal := none
  cursor : Option String := none
  deriving DecidableEq, Repr

/-- Point selection configuration (VL v5 `PointSelectionConfig`). -/
structure PointConfig (F : Type) where
  /-- Event stream that triggers selection. Default: `click`. -/
  on : Option EventStreamOrDisabled := none
  /-- Event stream that clears the selection. Default: `dblclick`. -/
  clear : Option EventStreamOrDisabled := none
  /-- Toggle expression or boolean. When a string, it is a Vega
  expression evaluated on each event; when `true`, multi-select
  with shift-click. -/
  toggle : Option (Sum Bool String) := none
  /-- Use nearest datum under the pointer. -/
  nearest : Option Bool := none
  /-- Encoding channels for projection. -/
  encodings : Option (List SelectionChannel) := none
  /-- Field names for projection. -/
  fields : Option (List F) := none
  /-- Multi-view resolution strategy. -/
  resolve : Option SelectionResolve := none
  -- Note: `deriving Repr` omitted because `EventStreamOrDisabled` (from the
  -- mutual `EventStream`/`EventStreamModifiers` block) lacks a `Repr` instance.
  -- Lean 4 cannot auto-derive `Repr` for mutual inductives. Manual instances
  -- can be added when needed.

/-- Interval selection configuration (VL v5 `IntervalSelectionConfig`). -/
structure IntervalConfig (F : Type) where
  /-- Event stream that triggers selection. Default: `mousedown`. -/
  on : Option EventStreamOrDisabled := none
  /-- Event stream that clears the selection. Default: `dblclick`. -/
  clear : Option EventStreamOrDisabled := none
  /-- Translate event stream or boolean.  Controls drag panning. -/
  translate : Option (Sum Bool String) := none
  /-- Zoom event stream or boolean.  Controls scroll zooming. -/
  zoom : Option (Sum Bool String) := none
  /-- Brush mark appearance. -/
  mark : Option BrushConfig := none
  /-- Encoding channels for projection. -/
  encodings : Option (List SelectionChannel) := none
  /-- Field names for projection. -/
  fields : Option (List F) := none
  /-- Multi-view resolution strategy. -/
  resolve : Option SelectionResolve := none
  -- Note: `deriving Repr` omitted — same mutual-inductive limitation.

/-- A rich selection type with full configuration.  Extends
`SelectionType` from the simple model. -/
inductive SelectionConfig (F : Type) where
  | point (config : PointConfig F := {})
  | interval (config : IntervalConfig F := {})

/-- The full VL v5 selection parameter (rich model). -/
structure Parameter (F : Type) where
  /-- Required unique name. -/
  name : String
  /-- Selection type with configuration. -/
  select : SelectionConfig F
  /-- Input binding specification. -/
  bind : Option (BindingSpec F) := none
  /-- Initial selection value (opaque JSON value). -/
  value : Option (Silmaril.Formats.Json.Scalar Silmaril.Formats.Json.Decimal) := none
  /-- Restrict selection to specific named views. -/
  views : Option (List String) := none

/-! ## Simple ↔ Rich morphisms -/

variable {F : Type}

/-- Extract the selection type from a rich config. -/
def SelectionConfig.toSimpleType : SelectionConfig F → SelectionType
  | .point _ => .point
  | .interval _ => .interval

/-- Extract the projected fields from a rich config. -/
def SelectionConfig.simpleFields : SelectionConfig F → Option (List F)
  | .point c => c.fields
  | .interval c => c.fields

/-- **Restrict** the rich model to the simple model, retaining only
the name, selection type, and projected fields.  This is a
forgetful functor: `restrict ∘ lift = id` on `SelectionDef`. -/
def Parameter.restrict (p : Parameter F) : SelectionDef F :=
  { name := p.name
    select := p.select.toSimpleType
    fields := p.select.simpleFields }

/-- **Lift** the simple model to the rich model with default
configuration (no event bindings, no resolve, no input bindings).
`lift` is a right inverse of `restrict`:
`(lift s).restrict = s`. -/
def lift (s : SelectionDef F) : Parameter F :=
  { name := s.name
    select := match s.select with
      | .point => .point { fields := s.fields }
      | .interval => .interval { fields := s.fields } }

/-- **Erase** a rich parameter to its simple projection.
Synonym for `restrict`; named separately for domain clarity
(erase the interactive event metadata). -/
abbrev Parameter.erase := @Parameter.restrict

/-! ## Agreement on the common fragment -/

/-- Lifting a simple def and restricting it back is the identity. -/
theorem restrict_lift (s : SelectionDef F) :
    (lift s).restrict = s := by
  cases s with | mk name select fields =>
  cases select <;> rfl

/-- The name is preserved by restrict. -/
theorem Parameter.restrict_name (p : Parameter F) :
    p.restrict.name = p.name := by
  simp [restrict]

/-- The selection type is preserved by restrict. -/
theorem Parameter.restrict_selectType (p : Parameter F) :
    p.restrict.select = p.select.toSimpleType := by
  simp [restrict]

/-- The fields are preserved by restrict. -/
theorem Parameter.restrict_fields (p : Parameter F) :
    p.restrict.fields = p.select.simpleFields := by
  simp [restrict]

end Silmaril.Formats.VegaLite.Selection
