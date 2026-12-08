module

public import Silmaril.Formats.VegaLite.Selection.Runtime.Defs
public import Silmaril.Formats.VegaLite.Condition.Defs

/-! # Condition runtime: evaluating FullChannelDef against selection state

Connects the `FullChannelDef` conditional encoding model (from
`Condition.Defs`) to the existing selection runtime (from
`Selection.Runtime.Defs`).

## Design

`evalFullChannelDef` evaluates each `FullChannelDef` variant against
a `RuntimeStore`, `PredicateEnv`, and datum tuple:

| Variant | Evaluation |
|---|---|
| `.fieldBase` | Delegates to `evalOrderedConditions` (exact agreement) |
| `.valueWithValues` | Ordered conditions via `firstGuardMatch`; fallback to base value |
| `.valueWithField` | Single field condition; true → field encoding, false → base value |
| `.valueWithDatum` | Single datum condition; true → datum literal, false → base value |
| `.valuePlain` | Immediate value (no condition) |

## Result type

`FullChannelResult` extends `ChannelResult` to cover field encoding
and datum outcomes from field/datum condition branches.

## Absent vs null fallback

When all conditions are false and the outer value is:
- `some v` — fallback to `.value v` (including explicit null)
- `none` (absent) — `.noFallback` (the channel has no applicable encoding)

This matches VL v5's `ValueDefWithCondition` with `minProperties: 1`
where only `condition` is present and no `value` key exists.

## Condition-only entry point

`validateConditionalOpt` accepts an optional base, supporting the
VL `minProperties: 1` schema where `{condition: ...}` alone (no
`value` key) is valid.

## Explicit non-claims

- Per-channel type constraints are not enforced
- Datum evaluation in data space is not modeled (datum branch returns
  the literal; actual scale transform is a Vega runtime concern)
- Field encoding evaluation (the field encoding itself) is returned
  as-is; channel-dependent compilation is a VL compiler concern
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Condition.Runtime

open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Data
open Silmaril.Formats.VegaLite.Selection
open Silmaril.Formats.VegaLite.Selection.Runtime
open Silmaril.Formats.VegaLite.Condition

/-! ## Result type -/

/-- Result of evaluating a `FullChannelDef` against selection state.

Extends `ChannelResult` to cover the field encoding and datum outcomes
that `FullChannelDef`'s field/datum condition branches can produce.

| Constructor | Meaning |
|---|---|
| `.value v` | A constant value applies (from a value condition or plain value) |
| `.channel ch` | The base channel def applies (field-base fallthrough) |
| `.fieldEncoding enc` | A field condition matched; its encoding applies |
| `.datum d` | A datum condition matched; the datum literal applies |
| `.noFallback` | All conditions false and no base value (absent `value` key) |
| `.unknown` | An earlier condition was unresolved (opaque expression/unknown param) | -/
inductive FullChannelResult (F : Type) (Temporal : Type) where
  /-- A constant value applies (condition matched or plain value). -/
  | value (v : Json.Scalar Json.Decimal)
  /-- The base channel def applies (field-base, all conditions false). -/
  | channel (ch : ChannelDef F Temporal)
  /-- A field condition matched; the field encoding applies.
  The caller is responsible for channel-dependent compilation. -/
  | fieldEncoding (encoding : ChannelDef F Temporal)
  /-- A datum condition matched; the datum literal (in data space) applies.
  The caller is responsible for scale transform. -/
  | datum (d : Json.Scalar Json.Decimal)
  /-- All conditions were false and no base value exists (absent `value` key).
  This corresponds to VL's condition-only form (`{condition: ...}` with
  no `value` property). -/
  | noFallback
  /-- An earlier condition was unresolved (expression, unknown param, etc.).
  Preserves the existing `ChannelResult.unknown` semantics. -/
  | unknown
  deriving Repr

/-! ## Lifting ChannelResult -/

variable {F Temporal : Type} in
/-- Lift a `ChannelResult` to a `FullChannelResult`.
Preserves the original semantics exactly. -/
def FullChannelResult.ofChannelResult :
    ChannelResult F Temporal → FullChannelResult F Temporal
  | .value v => .value v
  | .channel ch => .channel ch
  | .unknown => .unknown

/-! ## Value fallback helper -/

variable {F Temporal : Type} in
/-- Resolve a value-based fallback when all conditions are false.
- `some v` → `.value v` (the base value applies, including explicit null)
- `none` → `.noFallback` (absent value key; no applicable encoding) -/
def valueFallback (value : Option (Json.Scalar Json.Decimal))
    : FullChannelResult F Temporal :=
  match value with
  | some v => .value v
  | none => .noFallback

/-! ## Full channel evaluation -/

variable {F Temporal : Type} in
/-- Evaluate a `FullChannelDef` against runtime state.

For each variant:

**`.fieldBase base conds`** — delegates to `evalOrderedConditions`
(exact agreement with the existing runtime path; see
`evalFullChannelDef_fieldBase_agrees`).

**`.valueWithValues value conds`** — evaluates conditions in order
via `firstGuardMatch`.  If a condition matches, returns `.value cv.value`.
If all conditions are false, returns the value fallback (`.value v` or
`.noFallback`).  If an earlier condition is unresolved, returns `.unknown`.

**`.valueWithField value fcv`** — evaluates the single field condition.
If true, returns `.fieldEncoding fcv.encoding`.
If false, returns the value fallback.
If unresolved, returns `.unknown`.

**`.valueWithDatum value dcv`** — evaluates the single datum condition.
If true, returns `.datum dcv.datum`.
If false, returns the value fallback.
If unresolved, returns `.unknown`.

**`.valuePlain value`** — immediately returns `.value value`. -/
def evalFullChannelDef [BEq F] [BEq (CellValue Temporal)]
    [CellValueOrd Temporal]
    (env : PredicateEnv F Temporal)
    (rstore : RuntimeStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (fch : FullChannelDef F Temporal) : FullChannelResult F Temporal :=
  match fch with
  | .fieldBase base conds =>
    -- Exact delegation to existing runtime
    FullChannelResult.ofChannelResult
      (evalOrderedConditions env rstore datum conds base)
  | .valueWithValues value conds =>
    match firstGuardMatch
      (fun cv => evalConditionTestFull env rstore datum cv.condition)
      conds with
    | some (some cv) => .value cv.value
    | some none => valueFallback value
    | none => .unknown
  | .valueWithField value fcv =>
    match evalConditionTestFull env rstore datum fcv.condition with
    | some true => .fieldEncoding fcv.encoding
    | some false => valueFallback value
    | none => .unknown
  | .valueWithDatum value dcv =>
    match evalConditionTestFull env rstore datum dcv.condition with
    | some true => .datum dcv.datum
    | some false => valueFallback value
    | none => .unknown
  | .valuePlain value =>
    .value value

/-! ## Agreement theorem

For the `.fieldBase` variant, `evalFullChannelDef` produces the same
outcome as `evalOrderedConditions` (lifted through `ofChannelResult`).
This is definitional: the implementation is a direct delegation. -/

variable {F Temporal : Type} in
/-- `evalFullChannelDef` on `.fieldBase` agrees exactly with
`evalOrderedConditions` from `Selection.Runtime.Defs`. -/
theorem evalFullChannelDef_fieldBase_agrees
    [BEq F] [BEq (CellValue Temporal)] [CellValueOrd Temporal]
    (env : PredicateEnv F Temporal)
    (rstore : RuntimeStore F Temporal)
    (datum : SelectionTuple F Temporal)
    (base : ChannelDef F Temporal)
    (conds : List (ConditionalValue F Temporal)) :
    evalFullChannelDef env rstore datum (.fieldBase base conds) =
    FullChannelResult.ofChannelResult
      (evalOrderedConditions env rstore datum conds base) := by
  simp [evalFullChannelDef]

/-! ## Projectable forms: agreement with RichChannelDef evaluation

For `FullChannelDef` values that project to `RichChannelDef` (via
`toRich?`), the evaluation through `evalFullChannelDef` agrees with
the evaluation through the existing `evalRichChannelDefWith` path
(modulo the `FullChannelResult` / `ChannelResult` lifting and the
difference between `RuntimeStore` and `SelectionStore`).

This agreement is structural for `.fieldBase` (above).  For
`.valueWithValues`, the evaluation uses the same `firstGuardMatch`
pattern over the same conditions.  The `.valuePlain` case is trivially
correct (returns the value immediately). -/

/-! ## Condition-only entry point

VL v5.21.0's `ValueDefWithCondition` has `minProperties: 1` and no
`required` properties.  This means `{condition: {...}}` alone (no
`value` key) is valid JSON.  The existing `validateConditional` requires
a `ChannelDef` base (which requires a value-based classification), so
it cannot represent the condition-only form.

`validateConditionalOpt` accepts `Option (ChannelDef F Temporal)` as
the base, handling:
- `some base` → delegates to existing `validateConditional`
- `none` → constructs the condition-only form with absent value -/

variable {F Temporal : Type} in
/-- Validate a conditional encoding with an optional base.

When `base = none`, the condition alone defines the encoding
(VL's `{condition: ...}` without a `value` key).  This is legal
per `minProperties: 1` in the VL v5.21.0 JSON schema.

For value conditions → `.valueWithValues none conds`
For field conditions → `.valueWithField none fcv`
For datum conditions → `.valueWithDatum none dcv`

When `base = some b`, delegates to `validateConditional`. -/
def validateConditionalOpt
    (base : Option (ChannelDef F Temporal))
    (branch : ConditionalBranch F Temporal) : ValidationResult F Temporal :=
  match base with
  | some b => validateConditional b branch
  | none =>
    match branch with
    | .value cv => .ok (.valueWithValues none [cv])
    | .fieldDef fcv =>
      if fcv.isWellFormed then .ok (.valueWithField none fcv)
      else .invalid "field condition encoding has no field or type"
    | .datumDef dcv => .ok (.valueWithDatum none dcv)

end Silmaril.Formats.VegaLite.Condition.Runtime
