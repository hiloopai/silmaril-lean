module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Collection.Thms
public import Silmaril.Formats.Parquet.PageBody.Collection.Thms
public import Silmaril.Formats.Compression.Gzip.Defs

/-! A GZIP-compressed flat REQUIRED V2 PLAIN INT32 page through the default
checked dispatch `payload`, kernel-checked and carried to the collection page
relation for the default `PageBody.table`.

The value region `01 00 00 00 FF FF FF FF` (values `1` and `-1`) is compressed
with the existing fixed-Huffman GZIP encoder `Gzip.encoderFixed`. The page
header declares 2 values, no nulls, 2 rows, empty level sections,
`is_compressed = true`, 26 stored bytes and 8 expanded bytes. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.Examples

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- The expanded value region. -/
def plainValues : List UInt8 := [0x01, 0x00, 0x00, 0x00, 0xFF, 0xFF, 0xFF, 0xFF]

/-- The stored page body: one fixed-Huffman GZIP member. -/
def stored : List UInt8 :=
  [31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 99, 100, 96, 96, 248, 15, 4, 0, 20, 255, 51, 119, 8, 0, 0, 0]

/-- The stored body is the existing encoder's output. -/
theorem stored_eq : stored = Gzip.encoderFixed plainValues := by decide +kernel

/-- Limits large enough for the example. -/
def limits : ScalarPage.Limits := ⟨1024, 1024, ⟨64, 64⟩, 1024⟩

/-- The page counts: 2 values, no nulls, 2 rows, no level bytes. -/
def counts : V2Counts := ⟨2, 0, 2, 0, 0⟩

/-- The read succeeds with the given slots, as a Boolean the kernel evaluates. -/
def readsAs (target : List (Option Int32)) : Bool :=
  match readRequiredV2 payload limits 2 ⟨26, 8⟩ counts (some true) stored with
  | .ok slots => slots == target
  | .error _ => false

/-- The compressed page reads as `1, -1`. -/
theorem read : readRequiredV2 payload limits 2 ⟨26, 8⟩ counts (some true) stored = .ok [some 1, some (-1)] := by
  have h : readsAs [some 1, some (-1)] = true := by decide +kernel
  unfold readsAs at h
  split at h
  · rename_i slots hread
    simp only [beq_iff_eq] at h
    rw [hread, h]
  · cases h

/-- It satisfies the collection page relation for the default collection. -/
theorem page : RequiredV2PageWith table 2 ⟨26, 8⟩ counts (some true) stored [some 1, some (-1)] :=
  readRequiredV2_sound payload limits 2 ⟨26, 8⟩ counts (some true) stored read

end Silmaril.Formats.Parquet.FlatColumn.Expanded.Examples
