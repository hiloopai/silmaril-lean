module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Collection.Thms
public import Silmaril.Formats.Parquet.PageBody.Collection.Thms
public import Silmaril.Formats.Compression.Gzip.Defs

/-! A GZIP-compressed flat OPTIONAL V2 PLAIN INT32 page with mixed nulls,
through the default checked dispatch `payload`, kernel-checked and carried to
the collection page relation for the default `PageBody.table`.

Six slots `5, null, -7, null, null, 9`:

- **level prefix, stored raw:** `03 25`, definition levels `1 0 1 0 0 1` in one
  bit-packed group;
- **value suffix, GZIP-compressed:** the PLAIN region for `5, -7, 9`, compressed
  with the existing fixed-Huffman `Gzip.encoderFixed` (31 bytes).

The header declares 6 values, 3 nulls, 6 rows, no repetition bytes, 2
definition bytes, `is_compressed = true`, 33 stored and 14 expanded bytes. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalExamples

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- The expanded PLAIN value region. -/
def plainValues : List UInt8 := [0x05, 0x00, 0x00, 0x00, 0xF9, 0xFF, 0xFF, 0xFF, 0x09, 0x00, 0x00, 0x00]

/-- The compressed value suffix. -/
def compressedValues : List UInt8 :=
  [31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 99, 101, 96, 96, 248, 249, 255, 255, 127, 78, 32, 13, 0, 228, 215, 204,
    194, 12, 0, 0, 0]

/-- The suffix is the existing encoder's output. -/
theorem compressedValues_eq : compressedValues = Gzip.encoderFixed plainValues := by decide +kernel

/-- The stored page body: raw level prefix, then the compressed values. -/
def stored : List UInt8 := [0x03, 0x25] ++ compressedValues

/-- Limits large enough for the example. -/
def limits : ScalarPage.Limits := ⟨1024, 1024, ⟨64, 64⟩, 1024⟩

/-- The page counts: 6 values, 3 nulls, 6 rows, no repetition bytes, 2 definition bytes. -/
def counts : V2Counts := ⟨6, 3, 6, 0, 2⟩

/-- The expected slots. -/
def expected : List (Option Int32) := [some 5, none, some (-7), none, none, some 9]

/-- The read's result is `target`, as a Boolean the kernel evaluates. -/
def readsAs (sizes : ScalarPage.Sizes) (target : List (Option Int32)) : Bool :=
  match readOptionalV2 payload limits 2 sizes counts (some true) stored with
  | .ok slots => slots == target
  | .error _ => false

/-- The compressed optional page reads as the mixed-null slots. -/
theorem read : readOptionalV2 payload limits 2 ⟨33, 14⟩ counts (some true) stored = .ok expected := by
  have h : readsAs ⟨33, 14⟩ expected = true := by decide +kernel
  unfold readsAs at h
  split at h
  · rename_i slots hread
    simp only [beq_iff_eq] at h
    rw [hread, h]
  · cases h

/-- It satisfies the collection page relation for the default collection. -/
theorem page : OptionalV2PageWith table 2 ⟨33, 14⟩ counts (some true) stored expected :=
  readOptionalV2_sound payload limits 2 ⟨33, 14⟩ counts (some true) stored read

/-- Whether the read fails, as a Boolean the kernel evaluates. -/
def rejects (sizes : ScalarPage.Sizes) : Bool :=
  match readOptionalV2 payload limits 2 sizes counts (some true) stored with
  | .ok _ => false
  | .error _ => true

/-- A declared expanded size that disagrees with the decompressed suffix is rejected. -/
theorem wrong_expanded : rejects ⟨33, 15⟩ = true := by decide +kernel

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalExamples
