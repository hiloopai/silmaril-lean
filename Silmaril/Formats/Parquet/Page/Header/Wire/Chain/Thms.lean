module

public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Defs
import Silmaril.Proofs.Formats.Parquet.Page.Header.Wire.Chain

/-! `Page.readPage` and `Page.readChunk` read byte-bound V2 frames back. These
results hold in this direction only: a successful read does not imply that the
frames are byte-bound. -/

public section

namespace Silmaril.Formats.Parquet.Page.HeaderWire

/-- A byte-bound V2 frame at `cursor` is exactly what `readPage` returns there. -/
theorem readPage_wire {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    {cursor : Nat} {frame : Frame} (inSource : chunk.stop ≤ source.length)
    (wire : WireFrame limits source chunk cursor frame) :
    readPage limits source chunk cursor = .ok frame :=
  Proofs.Formats.Parquet.Page.HeaderWire.Chain.readPage_wire inSource wire

/-- `readChunk` reconstructs a byte-bound V2 frame chain over the whole chunk, in
order, when the chunk lies in the source and the frames fit the page budget. -/
theorem readChunk_wire {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    {frames : List Frame} (framed : ChunkFrames limits source chunk frames) :
    readChunk limits source chunk = .ok frames :=
  Proofs.Formats.Parquet.Page.HeaderWire.Chain.readChunk_wire framed

/-- The source bytes determine the byte-bound frames of a chunk. -/
theorem ChunkFrames.unique {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    {frames frames' : List Frame} (framed : ChunkFrames limits source chunk frames)
    (framed' : ChunkFrames limits source chunk frames') : frames = frames' :=
  Proofs.Formats.Parquet.Page.HeaderWire.Chain.chunkFrames_unique framed framed'

/-- Forgetting the header bytes leaves a span-only `Page.Chain`. -/
theorem WireChain.toChain {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    {start stop : Nat} {frames : List Frame} (chain : WireChain limits source chunk start stop frames) :
    Chain chunk start stop frames :=
  Proofs.Formats.Parquet.Page.HeaderWire.Chain.wireChain_chain chain

end Silmaril.Formats.Parquet.Page.HeaderWire
