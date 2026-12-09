module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Collection.Defs
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Collection

/-! Laws of flat REQUIRED V2 PLAIN INT32 pages over a codec collection.

- **Soundness.** `readRequiredV2_sound`: every success of the readable page API
  over a checked slice decoder satisfies `RequiredV2PageWith t`. It uses only
  `C`'s slice soundness, `bodyWith_sound` and the exact checker.
- **Extents.** `extents`: the stored body has the declared compressed size, the
  declared uncompressed size is `4 · numValues`, and there are `numValues`
  slots.
- **Completeness is not claimed.** `Checked` carries no completeness, so a
  related page need not be read. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- Successful reads satisfy the collection page relation. -/
theorem readRequiredV2_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (codecId : Int) (sizes : ScalarPage.Sizes) (counts : V2Counts)
    (isCompressed : Option Bool) (stored : List UInt8) {slots : List (Option Int32)}
    (h : readRequiredV2 C limits codecId sizes counts isCompressed stored = .ok slots) :
    RequiredV2PageWith t codecId sizes counts isCompressed stored slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Collection.readRequiredV2_sound C limits codecId sizes counts isCompressed stored h

/-- Every size of a related page is determined by the metadata. -/
theorem extents {t : Lossless.Table Lossless.Bytes Int} {codecId : Int} {sizes : ScalarPage.Sizes}
    {counts : V2Counts} {isCompressed : Option Bool} {stored : List UInt8} {slots : List (Option Int32)}
    (h : RequiredV2PageWith t codecId sizes counts isCompressed stored slots) :
    stored.length = sizes.compressed ∧ sizes.uncompressed = 4 * counts.numValues ∧
      slots.length = counts.numValues :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Collection.extents h

end Silmaril.Formats.Parquet.FlatColumn.Expanded
