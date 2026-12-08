module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Collection.Defs
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Collection

/-! Laws of flat OPTIONAL V2 PLAIN INT32 pages over a codec collection.

- **Soundness.** `readOptionalV2_sound`: every success of the readable page API
  over a checked slice decoder satisfies `OptionalV2PageWith t`. It uses only
  `C`'s slice soundness, `bodyWith_sound` and the exact optional checker.
- **Extents.** `optional_extents`: the stored body is a raw level prefix of
  exactly `definitionBytes` bytes followed by the codec-covered value suffix of
  `compressed - definitionBytes` bytes. The declared uncompressed size is
  `definitionBytes + 4 · (numValues - nulls)`. There are `numValues` slots, and
  `nulls` of them are absent.
- **Completeness is not claimed.** -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- Successful reads satisfy the collection page relation. -/
theorem readOptionalV2_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (codecId : Int) (sizes : ScalarPage.Sizes) (counts : V2Counts)
    (isCompressed : Option Bool) (stored : List UInt8) {slots : List (Option Int32)}
    (h : readOptionalV2 C limits codecId sizes counts isCompressed stored = .ok slots) :
    OptionalV2PageWith t codecId sizes counts isCompressed stored slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Collection.readOptionalV2_sound C limits codecId sizes counts isCompressed stored h

/-- The raw level prefix, the codec-covered value suffix, and every count. -/
theorem optional_extents {t : Lossless.Table Lossless.Bytes Int} {codecId : Int} {sizes : ScalarPage.Sizes}
    {counts : V2Counts} {isCompressed : Option Bool} {stored : List UInt8} {slots : List (Option Int32)}
    (h : OptionalV2PageWith t codecId sizes counts isCompressed stored slots) :
    ∃ levels encoded,
      stored = levels ++ encoded ∧ levels.length = counts.definitionBytes ∧
      encoded.length = sizes.compressed - counts.definitionBytes ∧
      stored.length = sizes.compressed ∧
      sizes.uncompressed = counts.definitionBytes + 4 * (counts.numValues - counts.nulls) ∧
      slots.length = counts.numValues ∧ slots.count none = counts.nulls :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Collection.optional_extents h

end Silmaril.Formats.Parquet.FlatColumn.Expanded
