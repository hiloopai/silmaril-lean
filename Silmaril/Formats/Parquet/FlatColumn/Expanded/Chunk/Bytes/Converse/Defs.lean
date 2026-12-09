module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Defs
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Converse.Defs

/-! Header-window admission for required chunks.

The admission is checked on the exact frames returned by `Page.readChunk`. It
only supplies the header-grammar premise needed by the framing converse; it
does not assert decoder completeness.
-/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

/-- Every header window parsed for this chunk is admitted by the V2 converse. -/
def HeadersAdmitted (framing : Page.Limits) (source : Silmaril.Formats.Bytes)
    (chunk : Footer.Span) : Prop :=
  ∀ frames, Page.readChunk framing source chunk = .ok frames →
    Page.HeaderWire.FramesAdmitted framing source chunk frames

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
