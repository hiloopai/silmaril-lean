module

public import Silmaril.Formats.Parquet.Page.Header.Wire.Defs
public import Silmaril.Formats.Parquet.Page.Defs

/-!
# Byte-bound V2 frame chains

`Page.Chain` relates frames to a chunk's byte spans but says nothing about
the header bytes. `WireChain limits source chunk start stop frames` adds the
missing binding: every frame's header span is exactly the source slice
`[header.start, header.stop)`, and that slice is in `HeaderV2Wire` with the
frame's typed header. The header must also fit the reader's lookahead
budget, `limits.maxHeaderBytes`.

The relation is directional for the admitted Compact grammar of
`HeaderV2Wire`. Related bytes are read back by `Page.readChunk`
(`Thms.readChunk_wire`). Not every chunk that `Page.readChunk` accepts is
related: V1, dictionary and index pages, and Compact values outside the
grammar, are outside it.
-/

@[expose] public section

namespace Silmaril.Formats.Parquet.Page.HeaderWire

/-- The octets of `source` in `[start, stop)`, clamped to the source. -/
def sourceSlice (source : Bytes) (start stop : Nat) : List UInt8 :=
  (source.toList.drop start).take (stop - start)

/-- One framed V2 page at `cursor`: `Page.FrameWithin` spans, a header span whose
exact source slice is in `HeaderV2Wire` with the frame's header, and a header
no longer than the reader's lookahead. -/
structure WireFrame (limits : Limits) (source : Bytes) (chunk : Footer.Span) (cursor : Nat)
    (frame : Frame) : Prop where
  within : FrameWithin chunk cursor frame
  headerWire : HeaderV2Wire limits.header
    (sourceSlice source frame.header.start frame.header.stop) frame.value
  headerBudget : frame.header.stop ≤ cursor + limits.maxHeaderBytes

/-- Contiguous byte-bound V2 frames from `start` to `stop`, in wire order. -/
inductive WireChain (limits : Limits) (source : Bytes) (chunk : Footer.Span) :
    Nat → Nat → List Frame → Prop where
  | nil (cursor : Nat) : WireChain limits source chunk cursor cursor []
  | cons {start stop : Nat} {frame : Frame} {rest : List Frame}
      (here : WireFrame limits source chunk start frame)
      (next : WireChain limits source chunk frame.payload.stop stop rest) :
      WireChain limits source chunk start stop (frame :: rest)

/-- The whole chunk is one byte-bound V2 frame chain within the reader's bounds:
the chunk lies in the source, and the frames fit the page budget. -/
def ChunkFrames (limits : Limits) (source : Bytes) (chunk : Footer.Span)
    (frames : List Frame) : Prop :=
  chunk.start ≤ chunk.stop ∧ chunk.stop ≤ source.length ∧
    frames.length ≤ limits.maxPages ∧ WireChain limits source chunk chunk.start chunk.stop frames

end Silmaril.Formats.Parquet.Page.HeaderWire
