module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Defs
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Converse.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Converse.Thms

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Converse

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

private theorem pageMeta_v2 {header : Page.Header} {m : PageMeta} (meta' : pageMeta header = some m) :
    ∃ data, header.kind = .dataV2 data := by
  unfold pageMeta at meta'
  split at meta'
  · rename_i data kind
    exact ⟨data, kind⟩
  · cases meta'

public theorem framesV2_of_chunkPages {t : Lossless.Table Lossless.Bytes Int} {codecId : Int}
    {source : Silmaril.Formats.Bytes} {chunk : Footer.Span} {frames : List Page.Frame}
    {numRows : Nat} {slots : List (Option Int32)}
    (h : ChunkPages t codecId source chunk frames numRows slots) : Page.HeaderWire.FramesV2 frames := by
  obtain ⟨metas, related, -⟩ := chunk_counts h
  clear h
  intro frame mem
  induction related with
  | nil => cases mem
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact pageMeta_v2 head
    · exact ih tail

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Converse
