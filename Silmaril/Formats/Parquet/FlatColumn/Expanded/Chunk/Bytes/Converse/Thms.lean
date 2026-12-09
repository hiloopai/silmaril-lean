module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Converse.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Thms
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Converse.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Converse

/-! Soundness of the required V2 chunk reader on admitted header windows.

No decoder completeness theorem is stated: this is only the requested lift
from reader soundness to the source-bound `ChunkBytes` relation.
-/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- A successful required V2 read on admitted header windows is source-bound. -/
theorem read_sound_bytes {t : Lossless.Table Lossless.Bytes Int} {ε : Type}
    (C : Checked t ε) {limits : ScalarPage.Limits} {framing : Page.Limits}
    {codecId : Int} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)}
    (h : readRequiredV2Chunk C limits framing codecId source chunk numRows = .ok slots)
    (admitted : HeadersAdmitted framing source chunk) :
    ChunkBytes t codecId framing source chunk numRows slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Converse.read_sound_bytes
    C h admitted

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
