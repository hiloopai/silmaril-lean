module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Defs
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Defs

/-! # Byte-level optional column chunks

`ChunkPages` is stated for given frames. `ChunkBytes` removes that argument:
the frames must form a byte-bound V2 chain (`Page.HeaderWire.ChunkFrames`), so
each frame's header span holds `HeaderV2Wire` on its exact source slice. Since
such frames are determined by the source bytes
(`Page.HeaderWire.ChunkFrames.unique`), the caller chooses none of them.

The relation is directional for the admitted Compact header grammar. It
implies that the chunk reader succeeds (`Thms.read_complete_bytes`). A
successful read is not claimed to imply `ChunkBytes`, because the header reader
also accepts Compact values outside that grammar. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- The optional pages of one column chunk, with byte-bound V2 frames. -/
def ChunkBytes (t : Lossless.Table Lossless.Bytes Int) (codecId : Int) (framing : Page.Limits)
    (source : Silmaril.Formats.Bytes) (chunk : Footer.Span) (numRows : Nat)
    (slots : List (Option Int32)) : Prop :=
  ∃ frames, Page.HeaderWire.ChunkFrames framing source chunk frames ∧
    ChunkPages t codecId source chunk frames numRows slots

/-- Every page of `frames` has an admitted payload slice for the decoder. -/
def PagesAdmit (admit : Payload.Bounds → Int → Prop) (limits : ScalarPage.Limits) (codecId : Int)
    (frames : List Page.Frame) : Prop :=
  ∀ frame ∈ frames, ∀ m, pageMeta frame.value = some m →
    admit (limits.payloadBounds m.sizes (m.counts.repetitionBytes + m.counts.definitionBytes))
      (ScalarPage.v2Codec codecId (some m.isCompressed))

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk
