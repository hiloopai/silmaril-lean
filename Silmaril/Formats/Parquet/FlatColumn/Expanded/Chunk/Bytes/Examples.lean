module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Examples
public import Silmaril.Formats.Parquet.Page.Header.Wire.Examples
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! A byte-bound required V2 chunk over the checked three-page fixture.

The source is the existing 226-byte required PLAIN INT32 fixture from
`Chunk.Examples`; the three serialized headers are admitted by
`HeaderV2Wire`. This example binds the source bytes to the same frames used by
the required chunk relation, and independently checks the framing reader.
-/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunkBytesExamples

open Silmaril.Formats.Parquet.Page.HeaderWire
open Silmaril.Formats.Parquet.Page.HeaderWire.Examples (headerBytes header header_wire)
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.FlatColumn.Expanded
open Silmaril.Formats.Parquet.FlatColumn.Expanded.ChunkExamples
open Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

/-- The three frames in the existing required fixture. -/
def frames : List Page.Frame :=
  [⟨header, ⟨4, 28⟩, ⟨28, 36⟩⟩,
   ⟨header, ⟨36, 60⟩, ⟨60, 68⟩⟩,
   ⟨header, ⟨68, 92⟩, ⟨92, 100⟩⟩]

set_option maxRecDepth 100000 in
theorem slices : sourceSlice source 4 28 = headerBytes ∧
    sourceSlice source 36 60 = headerBytes ∧
    sourceSlice source 68 92 = headerBytes := by
  simp only [sourceSlice, source, fixtureBytes, Silmaril.Formats.Bytes.toList_ofList]
  decide

/- The fixture headers and frame bounds satisfy the byte-bound chain. -/
set_option maxRecDepth 100000 in
theorem chunkFrames : ChunkFrames {} source ⟨4, 100⟩ frames := by
  obtain ⟨first, second, third⟩ := slices
  refine ⟨by decide, by rw [source, Silmaril.Formats.Bytes.length_ofList]; decide,
    by decide, ?_⟩
  refine .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, ?_, by decide⟩ <|
    .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, ?_, by decide⟩ <|
    .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, ?_, by decide⟩
      (.nil 100)
  · exact first ▸ header_wire
  · exact second ▸ header_wire
  · exact third ▸ header_wire

def frame1 : Page.Frame := ⟨header, ⟨4, 28⟩, ⟨28, 36⟩⟩
def frame2 : Page.Frame := ⟨header, ⟨36, 60⟩, ⟨60, 68⟩⟩
def frame3 : Page.Frame := ⟨header, ⟨68, 92⟩, ⟨92, 100⟩⟩

private def frameReadsAs (frame : Page.Frame) (target : List (Option Int32)) : Bool :=
  match readFrame (ε := Payload.Error) payload limits 2 source frame with
  | .ok slots => slots == target
  | .error _ => false

theorem frame1_read :
    readFrame (ε := Payload.Error) payload limits 2 source frame1 = .ok [some 1, some (-1)] := by
  have h : frameReadsAs frame1 [some 1, some (-1)] = true := by decide +kernel
  unfold frameReadsAs at h
  split at h
  · rename_i slots hread
    simp only [beq_iff_eq] at h
    rw [hread, h]
  · cases h

theorem frame2_read :
    readFrame (ε := Payload.Error) payload limits 2 source frame2 = .ok [some 2, some (-2)] := by
  have h : frameReadsAs frame2 [some 2, some (-2)] = true := by decide +kernel
  unfold frameReadsAs at h
  split at h
  · rename_i slots hread
    simp only [beq_iff_eq] at h
    rw [hread, h]
  · cases h

theorem frame3_read :
    readFrame (ε := Payload.Error) payload limits 2 source frame3 = .ok [some 3, some (-3)] := by
  have h : frameReadsAs frame3 [some 3, some (-3)] = true := by decide +kernel
  unfold frameReadsAs at h
  split at h
  · rename_i slots hread
    simp only [beq_iff_eq] at h
    rw [hread, h]
  · cases h

/- The three required pages satisfy the framed page relation. -/
set_option maxRecDepth 100000 in
theorem pages : List.Forall₂ (FramePage table 2 source) frames
    [[some 1, some (-1)], [some 2, some (-2)], [some 3, some (-3)]] := by
  refine .cons ?_ <| .cons ?_ <| .cons ?_ .nil
  · exact readFrame_sound payload limits 2 source frame1 frame1_read
  · exact readFrame_sound payload limits 2 source frame2 frame2_read
  · exact readFrame_sound payload limits 2 source frame3 frame3_read

/-- The source-bound relation for the existing required fixture. -/
theorem chunkBytes : ChunkBytes table 2 {} source ⟨4, 100⟩ 6 expected := by
  exact ⟨frames, [[some 1, some (-1)], [some 2, some (-2)], [some 3, some (-3)]],
    chunkFrames, pages, rfl, by decide⟩

/-- The byte-bound frames are exactly what `Page.readChunk` reconstructs. -/
theorem read_chunk : Page.readChunk {} source ⟨4, 100⟩ = .ok frames :=
  Page.HeaderWire.readChunk_wire chunkFrames

private def readsAs (target : List Page.Frame) : Bool :=
  match Page.readChunk {} source ⟨4, 100⟩ with
  | .ok actual => actual == target
  | .error _ => false

/-- An independent kernel evaluation of the framing reader agrees. -/
example : readsAs frames = true := by decide +kernel

/-- The source-bound relation forgets header bytes to the existing chunk law. -/
theorem chunk_law : RequiredV2ChunkWith table 2 source ⟨4, 100⟩ 6 expected :=
  chunkBytes.toChunk

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunkBytesExamples
