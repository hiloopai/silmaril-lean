module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Defs
public import Silmaril.Formats.Parquet.Hybrid.Defs

/-! # Already expanded flat OPTIONAL V2 PLAIN INT32 data pages

The optional counterpart of `RequiredV2Int32`. A flat optional column has
maximum definition level 1 and maximum repetition level 0. A V2 page therefore
has an empty repetition section, and a definition section of exactly
`definitionBytes` bytes holding `numValues` definition levels. That section is
RLE/bit-packed hybrid at bit width 1 with no length prefix. No reader or
decode-success predicate appears in the relation.

`OptionalV2Int32 counts levels values slots` keeps these apart:

- **level counts:** `repetitionBytes = 0`, `rows = numValues`, and `numValues`
  fits Parquet's signed 32-bit count (`< Hybrid.runLimit = 2^31`);
- **definition levels:** the expanded level prefix has exactly `definitionBytes`
  bytes and is a `Hybrid.Wire 1 numValues` stream of levels, each at most 1;
- **nulls:** `nulls` is the number of level-0 slots;
- **values:** the value region is `PlainInt32` with exactly one value per
  level-1 slot, so the PLAIN region is consumed exactly;
- **slots:** `Assemble` fills level-1 slots with the values in order and
  level-0 slots with `none`.

`checkOptionalV2Int32` is a small executable post-expansion checker, equivalent
to the relation (`Thms.check_iff`). -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

/-- Definition levels and present values assemble into slots. -/
inductive Assemble : List Nat → List Int32 → List (Option Int32) → Prop
  | nil : Assemble [] [] []
  | present {levels : List Nat} {values : List Int32} {slots : List (Option Int32)} (value : Int32) :
      Assemble levels values slots → Assemble (1 :: levels) (value :: values) (some value :: slots)
  | absent {levels : List Nat} {values : List Int32} {slots : List (Option Int32)} :
      Assemble levels values slots → Assemble (0 :: levels) values (none :: slots)

/-- An expanded flat OPTIONAL V2 PLAIN INT32 data page. -/
def OptionalV2Int32 (counts : V2Counts) (levels values : List UInt8) (slots : List (Option Int32)) : Prop :=
  (counts.repetitionBytes = 0 ∧ counts.rows = counts.numValues ∧ counts.numValues < Hybrid.runLimit) ∧
    levels.length = counts.definitionBytes ∧
    ∃ (definitions : List Nat) (ints : List Int32),
      Hybrid.Wire 1 counts.numValues levels definitions ∧ (∀ d ∈ definitions, d ≤ 1) ∧
      counts.nulls = definitions.count 0 ∧ PlainInt32 values ints ∧ Assemble definitions ints slots

/-- Fill slots from definition levels and present values. -/
def fill : List Nat → List Int32 → Option (List (Option Int32))
  | [], [] => some []
  | 1 :: levels, value :: values => (fill levels values).map (some value :: ·)
  | 0 :: levels, values => (fill levels values).map (none :: ·)
  | _, _ => none

/-- Check an expanded flat OPTIONAL V2 PLAIN INT32 page. -/
def checkOptionalV2Int32 (counts : V2Counts) (levels values : List UInt8) : Option (List (Option Int32)) :=
  if counts.repetitionBytes = 0 ∧ counts.rows = counts.numValues ∧ levels.length = counts.definitionBytes then
    match Hybrid.decode 1 counts.numValues ⟨counts.numValues, levels.length⟩
        (Silmaril.Formats.Bytes.ofList levels) with
    | .error _ => none
    | .ok definitions =>
      if (∀ d ∈ definitions, d ≤ 1) ∧ counts.nulls = definitions.count 0 then
        match Plain.decodeInt32 (definitions.count 1) (Silmaril.Formats.Bytes.ofList values) with
        | .ok ints => fill definitions ints
        | .error _ => none
      else none
  else none

end Silmaril.Formats.Parquet.FlatColumn.Expanded
