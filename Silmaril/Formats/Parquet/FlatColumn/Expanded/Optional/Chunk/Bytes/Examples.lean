module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Thms
public import Silmaril.Formats.Parquet.PageBody.Collection.Complete.Thms
public import Silmaril.Formats.Parquet.Page.Header.Wire.Thms
public import Silmaril.Formats.ThriftCompact.Wire.Thms
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! A two-page optional chunk with serialized Compact page headers.

This is the two-page chunk of `Optional.Chunk.Examples` with each placeholder
header octet replaced by a real 21-byte Compact `PageHeader`. The header has
type 3, 6 stored and 6 expanded bytes, and V2 counts of 2 values, 1 null and
2 rows. It uses PLAIN, has 2 definition bytes and no repetition bytes, and
omits `is_compressed`, which defaults it to true:

`15 06 15 0c 15 0c 5c 15 04 15 02 15 04 15 00 15 04 15 00 00 00`

The column is UNCOMPRESSED (0). Page 1's body is `03 01 05 00 00 00`, giving
slots `5, null`. Page 2's body is `03 02 09 00 00 00`, giving slots `null, 9`.

The header spans are bound to `HeaderV2Wire`, so `ChunkBytes` holds with no
given frames. `read_complete_bytes` then gives the chunk reader's result from
the default `payload` decoder's completeness. Kernel evaluations of
`Page.readChunk` and of the chunk reader agree. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunkBytesExamples

open Silmaril.Formats.ThriftCompact Silmaril.Formats.ThriftCompact.Wire
open Silmaril.Formats.Parquet.Page.HeaderWire
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.FlatColumn.Expanded
open Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

def headerBytes : List UInt8 :=
  [0x15, 0x06, 0x15, 0x0c, 0x15, 0x0c, 0x5c,
    0x15, 0x04, 0x15, 0x02, 0x15, 0x04, 0x15, 0x00, 0x15, 0x04, 0x15, 0x00, 0x00,
    0x00]

def header : Page.Header := ⟨6, 6, none, .dataV2 ⟨2, 1, 2, 0, 2, 0, true⟩⟩

def headerFields : List (Int × Value) :=
  [(1, .int .i32 3), (2, .int .i32 6), (3, .int .i32 6),
    (8, .struct [(1, .int .i32 2), (2, .int .i32 1), (3, .int .i32 2), (4, .int .i32 0),
      (5, .int .i32 2), (6, .int .i32 0)])]

theorem header_wire : HeaderV2Wire {} headerBytes header := by
  refine ⟨headerFields, ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 0x06 1 (by decide) <|
      FieldsWire.i32 0x15 0x0c 1 (by decide) <|
      FieldsWire.i32 0x15 0x0c 1 (by decide) <|
      FieldsWire.struct (rest := [0x00]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 0x04 1 (by decide) <|
          FieldsWire.i32 0x15 0x02 1 (by decide) <|
          FieldsWire.i32 0x15 0x04 1 (by decide) <|
          FieldsWire.i32 0x15 0x00 1 (by decide) <|
          FieldsWire.i32 0x15 0x04 1 (by decide) <|
          FieldsWire.i32 0x15 0x00 1 (by decide) <| .stop 6)
        (.stop 8)
  · simp [Wire.Fits, Value.Fits, FieldsFit, headerFields]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, ?_⟩⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, by decide⟩

def sourceList : List UInt8 :=
  headerBytes ++ [0x03, 0x01, 0x05, 0x00, 0x00, 0x00] ++
    headerBytes ++ [0x03, 0x02, 0x09, 0x00, 0x00, 0x00]

def source : Silmaril.Formats.Bytes := Silmaril.Formats.Bytes.ofList sourceList

def chunk : Footer.Span := ⟨0, 54⟩

def frames : List Page.Frame := [⟨header, ⟨0, 21⟩, ⟨21, 27⟩⟩, ⟨header, ⟨27, 48⟩, ⟨48, 54⟩⟩]

/-- Limits large enough for the example. -/
def limits : ScalarPage.Limits := ⟨1024, 1024, ⟨64, 64⟩, 1024⟩

def expected : List (Option Int32) := [some 5, none, none, some 9]

theorem chunkFrames : ChunkFrames {} source chunk frames := by
  have first : sourceSlice source 0 21 = headerBytes := by
    simp only [sourceSlice, source, Silmaril.Formats.Bytes.toList_ofList]; decide
  have second : sourceSlice source 27 48 = headerBytes := by
    simp only [sourceSlice, source, Silmaril.Formats.Bytes.toList_ofList]; decide
  refine ⟨by decide, by rw [source, Silmaril.Formats.Bytes.length_ofList]; decide, by decide, ?_⟩
  refine .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, first ▸ header_wire, by decide⟩ <|
    .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, second ▸ header_wire, by decide⟩
      (.nil 54)

/-- The page reads succeed with `target`, as a Boolean the kernel evaluates. -/
def pagesAs (target : List (Option Int32)) : Bool :=
  match readPages payload limits 0 source frames 4 with
  | .ok slots => slots == target
  | .error _ => false

theorem pages : readPages payload limits 0 source frames 4 = .ok expected := by
  have h : pagesAs expected = true := by decide +kernel
  unfold pagesAs at h
  split at h
  · rename_i slots hread
    simp only [beq_iff_eq] at h
    rw [hread, h]
  · cases h

/-- The byte-level chunk relation, with no frames given. -/
theorem chunkBytes : ChunkBytes table 0 {} source chunk 4 expected :=
  ⟨frames, chunkFrames, by decide, by rw [source, Silmaril.Formats.Bytes.length_ofList]; decide,
    chunkFrames.2.2.2.toChain, readPages_sound payload limits 0 source frames 4 pages⟩

/-- Byte-level completeness gives the chunk reader's result. -/
theorem read : readChunk payload limits {} 0 source chunk 4 = .ok expected := by
  refine read_complete_bytes payload_completeOn ?_ chunkBytes
  intro found framed
  rw [ChunkFrames.unique framed chunkFrames]
  intro frame mem m projected
  simp only [frames, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;>
  · simp only [pageMeta, header] at projected
    cases projected
    exact ⟨.inl (by decide), by decide, by decide⟩

private def readsAs (expectedFrames : List Page.Frame) (target : List (Option Int32)) : Bool :=
  (match Page.readChunk {} source chunk with
    | .ok actual => actual == expectedFrames
    | .error _ => false) &&
  (match readChunk payload limits {} 0 source chunk 4 with
    | .ok slots => slots == target
    | .error _ => false)

/-- Independent kernel evaluations of `Page.readChunk` and the chunk reader agree. -/
example : readsAs frames expected = true := by decide +kernel

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunkBytesExamples
