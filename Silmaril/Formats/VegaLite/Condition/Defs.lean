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

end Silmaril.Formats.VegaLite.Condition
