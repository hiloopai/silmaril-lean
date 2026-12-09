module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Defs
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Converse.Defs

/-! Header-window admission for an optional chunk: the exact parser windows
at the frames `Page.readChunk` returns reach no unsupported Compact field type.
This is a property of the source bytes, because the frames, and hence the
windows, are determined by them. It does not mention `ChunkFrames`,
`ChunkBytes` or `HeaderV2Wire`. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

/-- Header windows along the frames `Page.readChunk` returns are admitted. -/
def HeadersAdmitted (framing : Page.Limits) (source : Silmaril.Formats.Bytes) (chunk : Footer.Span) :
    Prop :=
  ∀ frames, Page.readChunk framing source chunk = .ok frames →
    Page.HeaderWire.FramesAdmitted framing source chunk frames

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk
