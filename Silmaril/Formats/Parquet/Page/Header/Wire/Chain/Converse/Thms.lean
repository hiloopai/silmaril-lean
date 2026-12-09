module

public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Converse.Defs
import Silmaril.Proofs.Formats.Parquet.Page.Header.Wire.Chain.Converse

/-! Converse of `readChunk_wire` on the admitted header grammar. -/

public section

namespace Silmaril.Formats.Parquet.Page.HeaderWire

/-- Suppose `Page.readChunk` returns `frames`, every frame is a V2 data page,
and every header window the reader parsed is admitted. Then the frames are
byte-bound. With `readChunk_wire` and `ChunkFrames.unique`, `ChunkFrames`
describes exactly the reader's result on such chunks. -/
theorem chunkFrames_of_readChunk {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    {frames : List Frame} (run : readChunk limits source chunk = .ok frames)
    (admitted : FramesAdmitted limits source chunk frames) (v2 : FramesV2 frames) :
    ChunkFrames limits source chunk frames :=
  Proofs.Formats.Parquet.Page.HeaderWire.Chain.Converse.chunkFrames_of_readChunk run admitted v2

end Silmaril.Formats.Parquet.Page.HeaderWire
