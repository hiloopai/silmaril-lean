module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Thms
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

/-! Laws of byte-bound required V2 column chunks.

The source-bound relation reads back to the frame chain selected by the wire
reader, and forgets header bytes to the existing span-bound chunk relation.
No decoder completeness theorem is stated: required decoding is sound only.
-/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- Byte-bound frames are exactly the frames returned by `Page.readChunk`. -/
theorem ChunkBytes.framed {t : Lossless.Table Lossless.Bytes Int} {codecId : Int}
    {framing : Page.Limits} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)}
    (h : ChunkBytes t codecId framing source chunk numRows slots) :
    ∃ (frames : List Page.Frame) (pages : List (List (Option Int32))),
      Page.readChunk framing source chunk = .ok frames ∧
      List.Forall₂ (FramePage t codecId source) frames pages ∧
      slots = pages.flatten ∧ slots.length = numRows := by
  obtain ⟨frames, pages, framed, rel, hslots, hlen⟩ := h
  exact ⟨frames, pages, Page.HeaderWire.readChunk_wire framed, rel, hslots, hlen⟩

/-- Forgetting serialized headers yields the existing required chunk relation. -/
theorem ChunkBytes.toChunk {t : Lossless.Table Lossless.Bytes Int} {codecId : Int}
    {framing : Page.Limits} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)}
    (h : ChunkBytes t codecId framing source chunk numRows slots) :
    RequiredV2ChunkWith t codecId source chunk numRows slots := by
  obtain ⟨frames, pages, framed, rel, hslots, hlen⟩ := h
  refine ⟨frames, pages, framed.1, framed.2.1, framed.2.2.2.toChain, rel, hslots, hlen⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
