module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Defs
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk

/-! Laws of column chunks of flat REQUIRED V2 PLAIN INT32 pages.

- **Soundness.** `readRequiredV2Chunk_sound`: every success of the checked chunk
  reader satisfies `RequiredV2ChunkWith t`. The framing comes from
  `Page.readChunk_chain`, and each page from `readRequiredV2_sound`.
- **Counts.** `slots_counts`: in a related chunk, every frame has V2 PLAIN
  metadata. Each page has no nulls and `rows = numValues`. The concatenated slots
  number the admitted `numRows`, which is also the sum of the pages' declared
  value counts.
- **Completeness is not claimed.** -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- One framed page read successfully satisfies the page relation. -/
theorem readFrame_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (codecId : Int) (source : Silmaril.Formats.Bytes) (frame : Page.Frame)
    {slots : List (Option Int32)} (h : readFrame C limits codecId source frame = .ok slots) :
    FramePage t codecId source frame slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.readFrame_sound C limits codecId source frame h

/-- Successful chunk reads satisfy the chunk relation. -/
theorem readRequiredV2Chunk_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (framing : Page.Limits) (codecId : Int) (source : Silmaril.Formats.Bytes)
    (chunk : Footer.Span) (numRows : Nat) {slots : List (Option Int32)}
    (h : readRequiredV2Chunk C limits framing codecId source chunk numRows = .ok slots) :
    RequiredV2ChunkWith t codecId source chunk numRows slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.readRequiredV2Chunk_sound C limits framing codecId source chunk numRows h

/-- The slots match the admitted rows and the pages' declared value and row counts. -/
theorem slots_counts {t : Lossless.Table Lossless.Bytes Int} {codecId : Int} {source : Silmaril.Formats.Bytes}
    {chunk : Footer.Span} {numRows : Nat} {slots : List (Option Int32)}
    (h : RequiredV2ChunkWith t codecId source chunk numRows slots) :
    ∃ (frames : List Page.Frame) (metas : List PageMeta),
      Page.Chain chunk chunk.start chunk.stop frames ∧
      List.Forall₂ (fun (f : Page.Frame) m => pageMeta f.value = some m) frames metas ∧
      slots.length = numRows ∧ (metas.map (·.counts.numValues)).sum = numRows ∧
      ∀ m ∈ metas, m.counts.rows = m.counts.numValues ∧ m.counts.nulls = 0 :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.slots_counts h

end Silmaril.Formats.Parquet.FlatColumn.Expanded
