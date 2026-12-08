module

public import Silmaril.Formats.VegaLite.Selection.Defs

/-! # Conditional encoding and predicate composition

Vega-Lite v5 conditional encoding lets a channel definition take
different values depending on a selection state or a data predicate.
This module provides:

1. **`PredicateComp`** — the VL predicate composition algebra
   (logical not/and/or over field predicates, parameter predicates,
   and expression strings), extending `FilterPredicate` from the
   simple model.
2. **`ConditionTest`** — the two conditioning modes: predicate-based
   (`test`) and parameter-based (`param`).
3. **`ConditionalValue`** — a conditional encoding on a channel,
   pairing a condition with a constant value.
4. **`RichChannelDef`** — extends `ChannelDef` with optional
   `condition`.

## Relationship to the simple model

The existing `FilterPredicate` in `VegaLite.Defs` provides
field-level predicates and boolean combinators.  `PredicateComp`
extends it with:
- `ParameterPredicate` (selection-driven predicates)
- `Expression` (opaque Vega expression strings)
- VL v5's `lte`/`gte` comparisons (the simple model has only `lt`/`gt`)

The `eraseToFilter?` function projects `PredicateComp` back to
`FilterPredicate` where possible, discarding parameter predicates
and expressions.

## Explicit non-claims

This module types the conditional encoding *declaration*.  It does
not evaluate predicates against data tuples or selection states.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Condition

open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Selection

/-- A parameter predicate: test whether a named selection parameter
is active.  The `empty` flag controls whether an empty selection
matches (default: `true`). -/
structure ParameterPredicate where
  param : String
  empty : Bool := true
  deriving DecidableEq, Repr

/-- A single predicate leaf in the VL v5 predicate composition.
Extends the field predicates from `FilterPredicate` with parameter
predicates, expression strings, and `lte`/`gte` comparisons. -/
inductive Predicate (F : Type) (Temporal : Type) where
  /-- Selection parameter test. -/
  | selection (pred : ParameterPredicate)
  /-- Opaque Vega expression string. -/
  | expr (expression : String)
  /-- Field comparison predicates (superset of `FilterPredicate`). -/
  | fieldEqual (field : F) (value : Json.Scalar Json.Decimal)
  | fieldOneOf (field : F) (values : List (Json.Scalar Json.Decimal))
  | fieldRange (field : F) (min max : Json.Scalar Json.Decimal)
  | fieldGt (field : F) (value : Json.Scalar Json.Decimal)
  | fieldLt (field : F) (value : Json.Scalar Json.Decimal)
  | fieldGte (field : F) (value : Json.Scalar Json.Decimal)
  | fieldLte (field : F) (value : Json.Scalar Json.Decimal)
  | fieldValid (field : F)
  /-- Temporal field predicate (uses the `Temporal` parameter). -/
  | temporal (field : F) (value : Temporal)
  deriving Repr

/-- Predicate composition: logical not/and/or over predicates.
Follows VL v5 `PredicateComposition`. -/
inductive PredicateComp (F : Type) (Temporal : Type) where
  | leaf (pred : Predicate F Temporal)
  | not (inner : PredicateComp F Temporal)
  | and (children : List (PredicateComp F Temporal))
  | or (children : List (PredicateComp F Temporal))
  deriving Repr

/-- A condition test: either a predicate composition or a parameter
reference. -/
inductive ConditionTest (F : Type) (Temporal : Type) where
  /-- Predicate-based condition (`test` in VL JSON). -/
  | test (predicate : PredicateComp F Temporal)
  /-- Selection-parameter-based condition (`param` in VL JSON). -/
  | param (name : String) (empty : Bool := true)
  deriving Repr

/-- A conditional value encoding: pairs a condition with a constant
value.  This is the `condition` property on VL channel definitions.
When the condition holds, the value overrides the channel's normal
encoding. -/
structure ConditionalValue (F : Type) (Temporal : Type) where
  condition : ConditionTest F Temporal
  value : Json.Scalar Json.Decimal
  deriving Repr

/-- A rich channel definition extending `ChannelDef` with conditional
encoding.  Vega-Lite v5 supports an **array** of conditional values
(evaluated in order, first-match-wins) on channels with an outer
field/datum encoding.  `none` means no conditional behavior; an
empty list is semantically equivalent.

Evaluation order (VL v5 `conditional.ts`):
1. Conditions in array order — first `true` wins, its value applies
2. If all conditions are `false` — base encoding applies
3. If an earlier condition is unresolvable — evaluation stops (`unknown`)

See `Selection.Runtime.Defs.evalOrderedConditions` for the runtime
evaluator and `Selection.Runtime.Defs.firstGuardMatch` for the
early-stop semantics. -/
structure RichChannelDef (F : Type) (Temporal : Type) where
  /-- The base channel definition. -/
  base : ChannelDef F Temporal
  /-- Ordered conditional value encodings (first-match-wins).
  `none` means no conditions; `some []` is equivalent to `none`. -/
  condition : Option (List (ConditionalValue F Temporal)) := none
  deriving Repr

/-! ## Morphisms between predicate algebras

`FilterPredicate` from `VegaLite.Defs` has both leaf predicates
(`fieldEqual`, `fieldGt`, etc.) and boolean combinators (`and`,
`or`, `not`).  `PredicateComp` separates these: leaves are
`Predicate` values, and boolean structure is in the `PredicateComp`
constructors.

The embedding `PredicateComp.ofFilter` is the canonical morphism. -/

variable {F Temporal : Type} in
/-- Embed a simple `FilterPredicate` into the rich `PredicateComp`.
This is a full, structure-preserving embedding.  Leaf predicates
become `Predicate` leaves; boolean combinators become `PredicateComp`
constructors. -/
def PredicateComp.ofFilter : FilterPredicate F Temporal → PredicateComp F Temporal
  | .fieldEqual f v => .leaf (.fieldEqual f v)
  | .fieldOneOf f vs => .leaf (.fieldOneOf f vs)
  | .fieldRange f mn mx => .leaf (.fieldRange f mn mx)
  | .fieldGt f v => .leaf (.fieldGt f v)
  | .fieldLt f v => .leaf (.fieldLt f v)
  | .fieldValid f => .leaf (.fieldValid f)
  | .temporal f v => .leaf (.temporal f v)
  | .and l r => .and [PredicateComp.ofFilter l, PredicateComp.ofFilter r]
  | .or l r => .or [PredicateComp.ofFilter l, PredicateComp.ofFilter r]
  | .not p => .not (PredicateComp.ofFilter p)

variable {F Temporal : Type} in
/-- Project a rich `Predicate` leaf back to a simple `FilterPredicate`,
returning `none` for constructs that have no simple counterpart
(selection predicates, expressions, `lte`/`gte`). -/
def Predicate.toFilter? : Predicate F Temporal → Option (FilterPredicate F Temporal)
  | .fieldEqual f v => some (.fieldEqual f v)
  | .fieldOneOf f vs => some (.fieldOneOf f vs)
  | .fieldRange f mn mx => some (.fieldRange f mn mx)
  | .fieldGt f v => some (.fieldGt f v)
  | .fieldLt f v => some (.fieldLt f v)
  | .fieldValid f => some (.fieldValid f)
  | .temporal f v => some (.temporal f v)
  | .selection _ => none
  | .expr _ => none
  | .fieldGte _ _ => none
  | .fieldLte _ _ => none

variable {F Temporal : Type} in
/-- Project a rich `PredicateComp` back to a simple `FilterPredicate`,
returning `none` if any leaf is a selection predicate, expression,
or `lte`/`gte` that has no simple counterpart.

**Semantic guarantee:** when `eraseToFilter?` succeeds, the resulting
`FilterPredicate` is structurally identical to the original on the
common field-predicate fragment. -/
def PredicateComp.eraseToFilter? : PredicateComp F Temporal →
    Option (FilterPredicate F Temporal)
  | .leaf p => p.toFilter?
  | .not inner => do
      let f ← inner.eraseToFilter?
      some (.not f)
  | .and children => do
      match children with
      | [] => none
      | [c] => c.eraseToFilter?
      | c :: cs =>
          let f ← c.eraseToFilter?
          cs.foldlM (fun acc c' => do
            let f' ← c'.eraseToFilter?
            some (.and acc f')) f
  | .or children => do
      match children with
      | [] => none
      | [c] => c.eraseToFilter?
      | c :: cs =>
          let f ← c.eraseToFilter?
          cs.foldlM (fun acc c' => do
            let f' ← c'.eraseToFilter?
            some (.or acc f')) f

/-! ## RichChannelDef ↔ ChannelDef -/

variable {F Temporal : Type} in
/-- Restrict a rich channel def to a simple one, discarding the condition. -/
def RichChannelDef.restrict (rch : RichChannelDef F Temporal) : ChannelDef F Temporal :=
  rch.base

variable {F Temporal : Type} in
/-- Lift a simple channel def to a rich one with no condition. -/
def RichChannelDef.lift (ch : ChannelDef F Temporal) : RichChannelDef F Temporal :=
  { base := ch }

variable {F Temporal : Type} in
/-- Convenience: construct a `RichChannelDef` with a single condition.
Wraps the condition in a singleton list. -/
def RichChannelDef.withSingleCondition
    (base : ChannelDef F Temporal)
    (cv : ConditionalValue F Temporal) : RichChannelDef F Temporal :=
  { base := base, condition := some [cv] }

variable {F Temporal : Type} in
/-- Restrict after lift is the identity. -/
theorem RichChannelDef.restrict_lift (ch : ChannelDef F Temporal) :
    (RichChannelDef.lift ch).restrict = ch := by
  simp [lift, restrict]

/-! ## Embedding FilterPredicate round-trip

The `ofFilter` / `eraseToFilter?` pair forms a section-retraction on
the common field-predicate fragment.  For leaf predicates, the round-trip
is immediate. -/

variable {F Temporal : Type} in
/-- Embedding a field-equal predicate and projecting back recovers
the original. -/
theorem PredicateComp.eraseToFilter_ofFilter_fieldEqual (f : F) (v : Json.Scalar Json.Decimal) :
    (PredicateComp.ofFilter (.fieldEqual (Temporal := Temporal) f v)).eraseToFilter? =
    some (.fieldEqual f v) := by
  simp [ofFilter, eraseToFilter?, Predicate.toFilter?]

variable {F Temporal : Type} in
/-- Embedding a field-valid predicate and projecting back recovers
the original. -/
theorem PredicateComp.eraseToFilter_ofFilter_fieldValid (f : F) :
    (PredicateComp.ofFilter (.fieldValid (Temporal := Temporal) f)).eraseToFilter? =
    some (.fieldValid f) := by
  simp [ofFilter, eraseToFilter?, Predicate.toFilter?]

variable {F Temporal : Type} in
/-- Embedding a temporal predicate and projecting back recovers
the original. -/
theorem PredicateComp.eraseToFilter_ofFilter_temporal (f : F) (v : Temporal) :
    (PredicateComp.ofFilter (.temporal f v)).eraseToFilter? =
    some (.temporal f v) := by
  simp [ofFilter, eraseToFilter?, Predicate.toFilter?]

/-! ## Field and datum conditional forms (VL v5.21.0)

VL v5 supports three conditional encoding forms:

| Outer encoding | Condition branch | Array? | Example |
|---|---|---|---|
| field/datum def | **value** conditions | yes | `{field: "Origin", condition: [{param: "sel", value: "red"}]}` |
| value only | **field** condition | no (single) | `{value: "grey", condition: {param: "sel", field: "Origin", type: "nominal"}}` |
| value only | **datum** condition | no (single) | `{value: 0, condition: {test: "datum.x > 50", datum: 100}}` |

The existing `ConditionalValue` / `RichChannelDef` model the first form
(value conditions on a field base).  The types below model the second and
third forms, and `FullChannelDef` captures all three with channel-aware
validation by construction: invalid combinations (e.g. field base + field
condition) are unrepresentable. -/

/-- A field conditional encoding: pairs a condition guard with a field-based
channel encoding.  VL v5 JSON: `{test/param: ..., field: ..., type: ...}`.

Only valid on channels where the outer encoding is a **value**.
Single only (no array form). -/
structure FieldConditionalValue (F : Type) (Temporal : Type) where
  /-- The condition guard. -/
  condition : ConditionTest F Temporal
  /-- The field encoding that applies when the condition is true.
  The `value` field of `ChannelDef` should be `none` for well-formed
  field conditionals. -/
  encoding : ChannelDef F Temporal
  deriving Repr

/-- A datum conditional encoding: pairs a condition guard with a datum
literal value.  VL v5 JSON: `{test/param: ..., datum: ...}`.

Only valid on channels where the outer encoding is a **value**.
Single only (no array form).  The datum goes through the channel's
scale transform (unlike `value` which is in visual space). -/
structure DatumConditionalValue (F : Type) (Temporal : Type) where
  /-- The condition guard. -/
  condition : ConditionTest F Temporal
  /-- The datum value (in data space, will be scaled). -/
  datum : Json.Scalar Json.Decimal
  deriving Repr

/-! ## Full channel definition with channel-aware validation

`FullChannelDef` captures all three conditional forms.  Invalid
combinations are unrepresentable by construction:

- `.fieldBase` only takes value conditions (no field/datum condition
  on a field base)
- `.valueWithField` / `.valueWithDatum` take a single field/datum
  condition (no array, no value condition on a value base)

This is the type-level encoding of VL v5.21.0's conditional encoding
rules. -/

/-- A full channel definition covering all VL v5.21.0 conditional forms.

The constructors enforce channel-aware validation:
- Field/datum base → value condition branches (array)
- Value base → single field or datum condition
- Invalid combinations cannot be constructed -/
inductive FullChannelDef (F : Type) (Temporal : Type) where
  /-- Outer field/datum encoding with value condition branches.
  Array allowed; first-match-wins in evaluation order.
  This matches the existing `RichChannelDef` form. -/
  | fieldBase
      (base : ChannelDef F Temporal)
      (conditions : List (ConditionalValue F Temporal) := [])
  /-- Outer value encoding with a single field condition branch.
  When the condition is true, the field encoding overrides the value. -/
  | valueWithField
      (value : Json.Scalar Json.Decimal)
      (condition : FieldConditionalValue F Temporal)
  /-- Outer value encoding with a single datum condition branch.
  When the condition is true, the datum (in data space) overrides the value. -/
  | valueWithDatum
      (value : Json.Scalar Json.Decimal)
      (condition : DatumConditionalValue F Temporal)
  /-- Plain value encoding with no condition. -/
  | valuePlain
      (value : Json.Scalar Json.Decimal)
  deriving Repr

/-! ### Embedding and projection -/

variable {F Temporal : Type} in
/-- Embed a `RichChannelDef` into the unified `FullChannelDef`.
Always succeeds: the existing form maps to `.fieldBase`. -/
def FullChannelDef.ofRich (rch : RichChannelDef F Temporal) : FullChannelDef F Temporal :=
  .fieldBase rch.base (rch.condition.getD [])

variable {F Temporal : Type} in
/-- Project a `FullChannelDef` back to a `RichChannelDef`.
Succeeds for `.fieldBase` and `.valuePlain`; returns `none` for
field/datum conditional forms (which `RichChannelDef` cannot represent). -/
def FullChannelDef.toRich? : FullChannelDef F Temporal → Option (RichChannelDef F Temporal)
  | .fieldBase base conds =>
    some { base := base, condition := if conds.isEmpty then none else some conds }
  | .valuePlain value =>
    some { base := { value := value }, condition := none }
  | .valueWithField _ _ => none
  | .valueWithDatum _ _ => none

variable {F Temporal : Type} in
/-- The `RichChannelDef` round-trip: embed then project back recovers
the original (modulo `none` ↔ `some []` normalization). -/
theorem FullChannelDef.toRich_ofRich_fieldBase
    (base : ChannelDef F Temporal) (conds : List (ConditionalValue F Temporal))
    (h : conds ≠ []) :
    (FullChannelDef.ofRich { base := base, condition := some conds }).toRich? =
    some { base := base, condition := some conds } := by
  simp [ofRich, toRich?, h]

/-! ### Explicit rejection of invalid forms

The following function provides dynamic validation for cases where
the outer encoding and condition shape are not statically known.
It explicitly rejects invalid combinations rather than silently
dropping the condition. -/

/-- Channel encoding context: does the outer definition use a field-based
encoding or a value-only encoding? -/
inductive OuterKind where
  /-- Outer encoding references a data field (has `field` or `type`). -/
  | fieldBased
  /-- Outer encoding is a constant value (only `value` is set). -/
  | valueBased
  deriving DecidableEq, Repr

variable {F Temporal : Type} in
/-- Classify a `ChannelDef` as field-based or value-based.
Field-based: has `field` or `type` set.
Value-based: only `value` is set (no field, no type). -/
def classifyOuter (ch : ChannelDef F Temporal) : OuterKind :=
  if ch.field.isSome || ch.type.isSome then .fieldBased
  else .valueBased

/-- The kind of a conditional branch (what it provides when true). -/
inductive BranchKind where
  | value | fieldDef | datumDef
  deriving DecidableEq, Repr

/-- A conditional branch: what the condition provides when true.
VL v5.21.0 supports three branch kinds on encoding channels. -/
inductive ConditionalBranch (F : Type) (Temporal : Type) where
  /-- Value conditional: provides a constant value. -/
  | value (cv : ConditionalValue F Temporal)
  /-- Field conditional: provides a field encoding. -/
  | fieldDef (fcv : FieldConditionalValue F Temporal)
  /-- Datum conditional: provides a datum literal. -/
  | datumDef (dcv : DatumConditionalValue F Temporal)
  deriving Repr

/-- Wire validation result for a conditional encoding. -/
inductive ValidationResult (F : Type) (Temporal : Type) where
  /-- Valid channel definition. -/
  | ok (ch : FullChannelDef F Temporal)
  /-- Invalid combination with a reason. -/
  | invalid (reason : String)
  deriving Repr

variable {F Temporal : Type} in
/-- Validate a conditional encoding from its parts.

**Explicitly rejects** (returns `.invalid` with reason):
- Field base + field condition (`"field base cannot have field condition"`)
- Field base + datum condition (`"field base cannot have datum condition"`)
- Value base + value condition list (`"value base cannot have value conditions; use field base"`)

**Accepts:**
- Field base + value conditions → `.fieldBase`
- Value base + field condition → `.valueWithField`
- Value base + datum condition → `.valueWithDatum` -/
def validateConditional
    (base : ChannelDef F Temporal)
    (branch : ConditionalBranch F Temporal) : ValidationResult F Temporal :=
  match classifyOuter base, branch with
  | .fieldBased, .value cv =>
    .ok (.fieldBase base [cv])
  | .valueBased, .fieldDef fcv =>
    .ok (.valueWithField (base.value.getD none) fcv)
  | .valueBased, .datumDef dcv =>
    .ok (.valueWithDatum (base.value.getD none) dcv)
  | .fieldBased, .fieldDef _ =>
    .invalid "field base cannot have field condition"
  | .fieldBased, .datumDef _ =>
    .invalid "field base cannot have datum condition"
  | .valueBased, .value _ =>
    .invalid "value base cannot have value conditions; use field base"

end Silmaril.Formats.VegaLite.Condition
