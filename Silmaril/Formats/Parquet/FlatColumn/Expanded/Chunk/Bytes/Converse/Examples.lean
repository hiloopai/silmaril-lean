module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Converse.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Examples
public import Silmaril.Formats.ThriftCompact.Wire.Converse.Thms
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! The required fixture's successful V2 read lifts to `ChunkBytes` once the
three parsed header windows are admitted. No decoder completeness is used. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunkBytesConverseExamples

open Silmaril.Formats.ThriftCompact
open Silmaril.Formats.ThriftCompact.Wire
open Silmaril.Formats.Parquet.Page.HeaderWire
open Silmaril.Formats.Parquet.Page.HeaderWire.Examples (headerBytes header header_wire)
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.FlatColumn.Expanded
open Silmaril.Formats.Parquet.FlatColumn.Expanded.ChunkExamples
open Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
open Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunkBytesExamples

/-- The fixture chunk span. -/
def chunk : Footer.Span := ⟨4, 100⟩

/- The three parser windows start with the corresponding serialized header. -/
set_option maxRecDepth 100000 in
theorem windows :
    (Footer.fileBytes source 4 (Page.headerWindowStop {} chunk 4)).toList =
      headerBytes ++ (source.toList.drop 28).take (100 - 28) ∧
    (Footer.fileBytes source 36 (Page.headerWindowStop {} chunk 36)).toList =
      headerBytes ++ (source.toList.drop 60).take (100 - 60) ∧
    (Footer.fileBytes source 68 (Page.headerWindowStop {} chunk 68)).toList =
      headerBytes ++ (source.toList.drop 92).take (100 - 92) := by
  simp [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, source, fixtureBytes, Page.headerWindowStop]
  decide

/-- Every header window parsed by the fixture's chunk read is admitted. -/
theorem headersAdmitted : HeadersAdmitted {} source chunk := by
  intro found run
  have known : Page.readChunk {} source chunk = .ok frames := by
    simpa [chunk] using Page.HeaderWire.readChunk_wire chunkFrames
  rw [known] at run
  cases run
  obtain ⟨fields, wire, -⟩ := header_wire
  intro frame mem
  simp only [frames, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · unfold WindowAdmitted
    dsimp only
    rw [windows.1]
    exact wire.not_reaches _
  · unfold WindowAdmitted
    dsimp only
    rw [windows.2.1]
    exact wire.not_reaches _
  · unfold WindowAdmitted
    dsimp only
    rw [windows.2.2]
    exact wire.not_reaches _

/-- The successful required read is source-bound on the pinned fixture. -/
theorem chunkBytes_of_read :
    ChunkBytes table 2 {} source chunk 6 expected :=
  read_sound_bytes payload read headersAdmitted

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunkBytesConverseExamples
