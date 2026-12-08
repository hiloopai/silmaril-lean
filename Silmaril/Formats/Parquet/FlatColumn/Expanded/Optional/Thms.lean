module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Defs
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional

/-! Laws of expanded flat OPTIONAL V2 PLAIN INT32 pages.

- `check_iff`: the post-expansion checker is exact for the relation.
- `fill_iff`: the slot filler is exactly `Assemble`.
- `counts`: a related page has `numValues` slots and `nulls` absent slots, and its
  PLAIN region has exactly `4 · (numValues - nulls)` bytes.
- `optional_unique`: the relation determines the slots.
- Kernel-checked mixed-null fixture: `5, null, -7, null, null, 9`, and rejections of
  a wrong null count and of a trailing PLAIN byte. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

/-- The slot filler is exactly `Assemble`. -/
theorem fill_iff (levels : List Nat) (values : List Int32) (slots : List (Option Int32)) :
    fill levels values = some slots ↔ Assemble levels values slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.fill_iff levels values slots

/-- The checker is exact for flat optional V2 pages. -/
theorem checkOptional_iff (counts : V2Counts) (levels values : List UInt8) (slots : List (Option Int32)) :
    checkOptionalV2Int32 counts levels values = some slots ↔ OptionalV2Int32 counts levels values slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.check_iff counts levels values slots

/-- Slot, null and PLAIN byte counts of a related page. -/
theorem optional_counts {counts : V2Counts} {levels values : List UInt8} {slots : List (Option Int32)}
    (h : OptionalV2Int32 counts levels values slots) :
    slots.length = counts.numValues ∧ slots.count none = counts.nulls ∧
      values.length = 4 * (counts.numValues - counts.nulls) :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.counts h

/-- The relation determines the slots. -/
theorem optional_unique {counts : V2Counts} {levels values : List UInt8} {slots slots' : List (Option Int32)}
    (h : OptionalV2Int32 counts levels values slots) (h' : OptionalV2Int32 counts levels values slots') :
    slots = slots' := by
  rw [← checkOptional_iff] at h h'
  exact Option.some.inj (h.symm.trans h')

/-- Six slots `5, null, -7, null, null, 9`: definition levels `1 0 1 0 0 1` in one
bit-packed group (`03 25`), and the PLAIN values `5, -7, 9`. -/
theorem mixed_nulls :
    OptionalV2Int32 ⟨6, 3, 6, 0, 2⟩ [0x03, 0x25]
      [0x05, 0x00, 0x00, 0x00, 0xF9, 0xFF, 0xFF, 0xFF, 0x09, 0x00, 0x00, 0x00]
      [some 5, none, some (-7), none, none, some 9] :=
  (checkOptional_iff _ _ _ _).mp (by decide +kernel)

/-- A wrong null count is rejected. -/
theorem wrong_nulls :
    checkOptionalV2Int32 ⟨6, 2, 6, 0, 2⟩ [0x03, 0x25]
      [0x05, 0x00, 0x00, 0x00, 0xF9, 0xFF, 0xFF, 0xFF, 0x09, 0x00, 0x00, 0x00] = none := by decide +kernel

/-- A trailing PLAIN byte is rejected: the value region must be consumed exactly. -/
theorem trailing_byte :
    checkOptionalV2Int32 ⟨6, 3, 6, 0, 2⟩ [0x03, 0x25]
      [0x05, 0x00, 0x00, 0x00, 0xF9, 0xFF, 0xFF, 0xFF, 0x09, 0x00, 0x00, 0x00, 0x00] = none := by decide +kernel

end Silmaril.Formats.Parquet.FlatColumn.Expanded
