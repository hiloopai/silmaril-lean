module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Defs
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded

/-! Laws of the expanded PLAIN INT32 page relation.

- `PlainInt32` coincides with the existing PLAIN INT32 decoder at its value
  count (`plainInt32_iff_decode`). The relation is stated by word layout; the
  decoder is shown to agree with it.
- The value region has `4 · numValues` bytes (`values_length`).
- The checker is exact for the flat required V2 shape (`check_iff`), so the
  relation determines its slots (`required_unique`). -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

/-- The declarative value region agrees with the existing PLAIN INT32 decoder. -/
theorem plainInt32_iff_decode (bytes : List UInt8) (ints : List Int32) :
    PlainInt32 bytes ints ↔ Plain.decodeInt32 ints.length (Silmaril.Formats.Bytes.ofList bytes) = .ok ints :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.plainInt32_iff_decode bytes ints

/-- A PLAIN INT32 region has four bytes per value. -/
theorem plainInt32_length {bytes : List UInt8} {ints : List Int32} (h : PlainInt32 bytes ints) :
    bytes.length = 4 * ints.length :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.plainInt32_length h

/-- The checker is exact for flat required V2 pages. -/
theorem check_iff (counts : V2Counts) (levels values : List UInt8) (slots : List (Option Int32)) :
    checkRequiredV2Int32 counts levels values = some slots ↔ RequiredV2Int32 counts levels values slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.check_iff counts levels values slots

/-- The value region of a flat required V2 page has `4 · numValues` bytes. -/
theorem values_length {counts : V2Counts} {levels values : List UInt8} {slots : List (Option Int32)}
    (h : RequiredV2Int32 counts levels values slots) : values.length = 4 * counts.numValues := by
  obtain ⟨_, _, ints, hl, hp, _⟩ := h
  rw [plainInt32_length hp, hl]

/-- The relation determines the slots. -/
theorem required_unique {counts : V2Counts} {levels values : List UInt8} {slots slots' : List (Option Int32)}
    (h : RequiredV2Int32 counts levels values slots) (h' : RequiredV2Int32 counts levels values slots') :
    slots = slots' := by
  rw [← check_iff] at h h'
  exact Option.some.inj (h.symm.trans h')

/-- Two values, `1` and `-1`, in a flat required V2 page. -/
theorem example_page :
    RequiredV2Int32 ⟨2, 0, 2, 0, 0⟩ [] [0x01, 0x00, 0x00, 0x00, 0xFF, 0xFF, 0xFF, 0xFF] [some 1, some (-1)] :=
  (check_iff _ _ _ _).mp (by decide)

end Silmaril.Formats.Parquet.FlatColumn.Expanded
