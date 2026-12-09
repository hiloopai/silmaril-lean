module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Converse.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Thms
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Converse.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Converse

/-! Byte-level soundness of the optional chunk reader on the admitted header
grammar, and the resulting characterization.

Each direction has its own assumptions:

- **Soundness** (`read_sound_bytes`): a successful read and header-window
  admissions give `ChunkBytes`. The admissions are checked on the parser
  windows at the frames `Page.readChunk` returned. No decoder contract is
  needed.
- **Completeness** (`read_complete_bytes`): `ChunkBytes` plus a decoder
  completeness contract and page admissions give a successful read. No
  header-window admission is needed, and no reader success is assumed.
- **Characterization** (`read_iff_bytes`): under all three assumptions, the
  reader returns `slots` exactly when `ChunkBytes` holds. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- A successful read on admitted header windows is a byte-level chunk. -/
theorem read_sound_bytes {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    {limits : ScalarPage.Limits} {framing : Page.Limits} {codecId : Int}
    {source : Silmaril.Formats.Bytes} {chunk : Footer.Span} {numRows : Nat}
    {slots : List (Option Int32)} (h : readChunk C limits framing codecId source chunk numRows = .ok slots)
    (admitted : HeadersAdmitted framing source chunk) :
    ChunkBytes t codecId framing source chunk numRows slots :=
  let ⟨frames, framed, pages⟩ := read_sound C limits framing codecId source chunk numRows h
  ⟨frames, Page.HeaderWire.chunkFrames_of_readChunk framed (admitted frames framed)
    (Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Converse.framesV2_of_chunkPages
      pages), pages⟩

/-- Under header-window admissions, a decoder completeness contract and page
admissions, the reader returns `slots` exactly when `ChunkBytes` holds. -/
theorem read_iff_bytes {t : Lossless.Table Lossless.Bytes Int} {ε : Type} {C : Checked t ε}
    {admit : Payload.Bounds → Int → Prop} (complete : C.CompleteOn admit) {limits : ScalarPage.Limits}
    {framing : Page.Limits} {codecId : Int} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)} (admitted : HeadersAdmitted framing source chunk)
    (admits : ∀ frames, Page.HeaderWire.ChunkFrames framing source chunk frames →
      PagesAdmit admit limits codecId frames) :
    readChunk C limits framing codecId source chunk numRows = .ok slots ↔
      ChunkBytes t codecId framing source chunk numRows slots :=
  ⟨fun h => read_sound_bytes C h admitted, read_complete_bytes complete admits⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk
