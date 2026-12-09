module

public import Silmaril.Formats.Parquet.Plain.Defs
public import Mathlib.Data.List.Forall2

/-! # Already expanded PLAIN INT32 data pages, declaratively

A relation from the **expanded** bytes of one data page (after any codec) to
its values and levels. No reader or decode-success predicate appears in it.

- `Int32Word word value`: four bytes, read little-endian as a two's-complement
  32-bit integer (Parquet PLAIN INT32).
- `PlainInt32 bytes values`: the bytes are exactly the concatenation of one
  `Int32Word` per value, in order.

**Shape: flat REQUIRED V2.** For a flat required column both maximum levels
are zero, so a V2 page has empty repetition and definition sections, no
nulls, and one row per value. `RequiredV2Int32 counts levels values slots`
keeps three groups of conditions apart:

- **level counts:** `repetitionBytes = 0`, `definitionBytes = 0`, `nulls = 0`,
  and `rows = numValues`;
- **input sizes:** the expanded level prefix is empty, and the value region is
  `PlainInt32` (so its length is `4 · numValues`, `Thms.values_length`);
- **value arity:** exactly `numValues` decoded integers, all present slots.

Optional columns (definition levels via `Hybrid.Wire`) are not covered here.

`checkRequiredV2Int32` is a small executable post-expansion checker. It is
equivalent to the relation (`Thms.check_iff`). -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

/-- One PLAIN INT32 value: four little-endian bytes, two's complement. -/
def Int32Word (word : List UInt8) (value : Int32) : Prop :=
  word.length = 4 ∧ value = (Plain.readUInt32Word word).toInt32

/-- PLAIN INT32 values: one word per value, concatenated in order. -/
def PlainInt32 (bytes : List UInt8) (values : List Int32) : Prop :=
  ∃ words : List (List UInt8), bytes = words.flatten ∧ List.Forall₂ Int32Word words values

/-- The level counts of a V2 data page header. -/
structure V2Counts where
  numValues : Nat
  nulls : Nat
  rows : Nat
  repetitionBytes : Nat
  definitionBytes : Nat
  deriving DecidableEq, Repr

/-- An expanded flat REQUIRED V2 PLAIN INT32 data page: its expanded level
prefix and value region, and the slots it denotes. -/
def RequiredV2Int32 (counts : V2Counts) (levels values : List UInt8) (slots : List (Option Int32)) : Prop :=
  (counts.repetitionBytes = 0 ∧ counts.definitionBytes = 0 ∧ counts.nulls = 0 ∧
      counts.rows = counts.numValues) ∧
    levels = [] ∧
    ∃ ints : List Int32, ints.length = counts.numValues ∧ PlainInt32 values ints ∧ slots = ints.map some

/-- Check an expanded flat REQUIRED V2 PLAIN INT32 page. -/
def checkRequiredV2Int32 (counts : V2Counts) (levels values : List UInt8) : Option (List (Option Int32)) :=
  if counts.repetitionBytes = 0 ∧ counts.definitionBytes = 0 ∧ counts.nulls = 0 ∧
      counts.rows = counts.numValues ∧ levels = [] then
    match Plain.decodeInt32 counts.numValues (Silmaril.Formats.Bytes.ofList values) with
    | .ok ints => some (ints.map some)
    | .error _ => none
  else none

end Silmaril.Formats.Parquet.FlatColumn.Expanded
