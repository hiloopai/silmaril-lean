module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Defs
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk

/-! Laws of optional column chunks.

- **Soundness.** `read_sound`: a successful chunk read gives the frames
  `Page.readChunk` produced and relates them (`ChunkPages`) to the
  concatenated nullable slots. `readPages_sound` is the same for given frames.
- **Completeness.** `read_complete`: given the framing outcome
  `Page.readChunk … = .ok frames`, a completeness contract for the slice
  decoder, and admission of every page's value-suffix slice, every related
  chunk is read. It uses no premise of page or chunk reader success.
- **Counts.** `chunk_counts`: every frame has V2 PLAIN metadata. The slots
  number the admitted rows, which is the sum of the pages' declared values.
  The absent slots number the sum of the pages' declared nulls. Each page has
  `rows = numValues`. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- Successful page reads over given frames relate them to the slots. -/
theorem readPages_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (codecId : Int) (source : Silmaril.Formats.Bytes) (frames : List Page.Frame)
    (numRows : Nat) {slots : List (Option Int32)}
    (h : readPages C limits codecId source frames numRows = .ok slots) :
    ∃ pages : List (List (Option Int32)),
      List.Forall₂ (FramePage t codecId source) frames pages ∧ slots = pages.flatten ∧ slots.length = numRows :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.readPages_sound C limits codecId source frames numRows h

/-- Successful chunk reads relate the frames `Page.readChunk` produced to the slots. -/
theorem read_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (framing : Page.Limits) (codecId : Int) (source : Silmaril.Formats.Bytes)
    (chunk : Footer.Span) (numRows : Nat) {slots : List (Option Int32)}
    (h : readChunk C limits framing codecId source chunk numRows = .ok slots) :
    ∃ frames, Page.readChunk framing source chunk = .ok frames ∧
      ChunkPages t codecId source chunk frames numRows slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.read_sound C limits framing codecId source chunk numRows h

/-- Under the framing outcome, a completeness contract and page admissions, every related chunk is read. -/
theorem read_complete {t : Lossless.Table Lossless.Bytes Int} {ε : Type} {C : Checked t ε}
    {admit : Payload.Bounds → Int → Prop} (complete : C.CompleteOn admit) {limits : ScalarPage.Limits}
    {framing : Page.Limits} {codecId : Int} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {frames : List Page.Frame} {numRows : Nat} {slots : List (Option Int32)}
    (framed : Page.readChunk framing source chunk = .ok frames)
    (admits : ∀ frame ∈ frames, ∀ m, pageMeta frame.value = some m →
      admit (limits.payloadBounds m.sizes (m.counts.repetitionBytes + m.counts.definitionBytes))
        (ScalarPage.v2Codec codecId (some m.isCompressed)))
    (h : ChunkPages t codecId source chunk frames numRows slots) :
    readChunk C limits framing codecId source chunk numRows = .ok slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.read_complete complete framed admits h

/-- Slot, row and null counts of a related chunk. -/
theorem chunk_counts {t : Lossless.Table Lossless.Bytes Int} {codecId : Int} {source : Silmaril.Formats.Bytes}
    {chunk : Footer.Span} {frames : List Page.Frame} {numRows : Nat} {slots : List (Option Int32)}
    (h : ChunkPages t codecId source chunk frames numRows slots) :
    ∃ metas : List PageMeta,
      List.Forall₂ (fun (f : Page.Frame) m => pageMeta f.value = some m) frames metas ∧
      slots.length = numRows ∧ (metas.map (·.counts.numValues)).sum = numRows ∧
      slots.count none = (metas.map (·.counts.nulls)).sum ∧
      ∀ m ∈ metas, m.counts.rows = m.counts.numValues :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.chunk_counts h

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk
