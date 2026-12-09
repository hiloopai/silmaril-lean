module

public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Defs
public import Silmaril.Formats.ThriftCompact.Wire.Converse.Defs

/-!
# Header grammar admission on parser windows

`Page.readPage` parses each header in the lookahead window
`Footer.fileBytes source cursor (headerWindowStop limits chunk cursor)`.
`WindowAdmitted limits source chunk cursor` says that this exact window reaches
no Compact field of an unsupported type (`ThriftCompact.Wire.ReachesUnsupported`).
It is a property of the source bytes at that cursor. It is stated without
`ChunkFrames`, `HeaderV2Wire` or any reader result.

`FramesAdmitted` applies it at the header cursor of every given frame. In the
converse (`Thms.chunkFrames_of_readChunk`), those frames are the ones that
`Page.readChunk` returned, so the admissions are checked exactly on the windows
the reader parsed.
-/

@[expose] public section

namespace Silmaril.Formats.Parquet.Page.HeaderWire

/-- The parser window at `cursor` reaches no unsupported Compact field type. -/
def WindowAdmitted (limits : Limits) (source : Bytes) (chunk : Footer.Span) (cursor : Nat) : Prop :=
  ¬ ThriftCompact.Wire.ReachesUnsupported limits.header.varintMode 0
    (Footer.fileBytes source cursor (headerWindowStop limits chunk cursor)).toList

/-- Every frame's header window is admitted. -/
def FramesAdmitted (limits : Limits) (source : Bytes) (chunk : Footer.Span)
    (frames : List Frame) : Prop :=
  ∀ frame ∈ frames, WindowAdmitted limits source chunk frame.header.start

/-- Every frame is a data page V2. -/
def FramesV2 (frames : List Frame) : Prop :=
  ∀ frame ∈ frames, ∃ data, frame.value.kind = .dataV2 data

end Silmaril.Formats.Parquet.Page.HeaderWire
