module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Thms
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

/-! Byte-level completeness of the optional chunk reader. No premise of framing,
page or chunk reader success is needed. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- Byte-bound frames, a decoder completeness contract and page admissions
make the chunk reader return the related slots. -/
theorem read_complete_wire {t : Lossless.Table Lossless.Bytes Int} {ε : Type} {C : Checked t ε}
    {admit : Payload.Bounds → Int → Prop} (complete : C.CompleteOn admit) {limits : ScalarPage.Limits}
    {framing : Page.Limits} {codecId : Int} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {frames : List Page.Frame} {numRows : Nat} {slots : List (Option Int32)}
    (framed : Page.HeaderWire.ChunkFrames framing source chunk frames)
    (admits : PagesAdmit admit limits codecId frames)
    (h : ChunkPages t codecId source chunk frames numRows slots) :
    readChunk C limits framing codecId source chunk numRows = .ok slots :=
  read_complete complete (Page.HeaderWire.readChunk_wire framed) admits h

/-- The same for `ChunkBytes`, with the admissions stated for the byte-bound
frames of the source, which are unique. -/
theorem read_complete_bytes {t : Lossless.Table Lossless.Bytes Int} {ε : Type} {C : Checked t ε}
    {admit : Payload.Bounds → Int → Prop} (complete : C.CompleteOn admit) {limits : ScalarPage.Limits}
    {framing : Page.Limits} {codecId : Int} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)}
    (admits : ∀ frames, Page.HeaderWire.ChunkFrames framing source chunk frames →
      PagesAdmit admit limits codecId frames)
    (h : ChunkBytes t codecId framing source chunk numRows slots) :
    readChunk C limits framing codecId source chunk numRows = .ok slots :=
  let ⟨_, framed, pages⟩ := h
  read_complete_wire complete framed (admits _ framed) pages

/-- A byte-level chunk is in particular a chunk over the frames `Page.readChunk` reads. -/
theorem ChunkBytes.framed {t : Lossless.Table Lossless.Bytes Int} {codecId : Int}
    {framing : Page.Limits} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span} {numRows : Nat}
    {slots : List (Option Int32)} (h : ChunkBytes t codecId framing source chunk numRows slots) :
    ∃ frames, Page.readChunk framing source chunk = .ok frames ∧
      ChunkPages t codecId source chunk frames numRows slots :=
  let ⟨frames, framed, pages⟩ := h
  ⟨frames, Page.HeaderWire.readChunk_wire framed, pages⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk
