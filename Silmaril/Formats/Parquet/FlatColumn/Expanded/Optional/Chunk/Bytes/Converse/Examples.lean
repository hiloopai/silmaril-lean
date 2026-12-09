module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Converse.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Examples
public import Silmaril.Formats.ThriftCompact.Wire.Converse.Thms
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! Both sides of header-window admission for optional chunks.

- **Admitted.** The serialized two-page chunk of `Bytes.Examples`. Its two
  parser windows are admitted, and `read_sound_bytes` recovers `ChunkBytes` from
  the reader's result alone.
- **Not admitted.** The same chunk with a `statistics` struct holding an `i8`
  field (`2c 13 07 00`) in the first page's V2 header. Kernel evaluation shows
  that `Page.readChunk` and the chunk reader still accept it with the same
  slots. The first window reaches an unsupported type, so `HeadersAdmitted`
  fails and the converse makes no claim. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunkBytesConverseExamples

open Silmaril.Formats.ThriftCompact Silmaril.Formats.ThriftCompact.Wire
open Silmaril.Formats.Parquet.Page.HeaderWire
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk
open Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunkBytesExamples

/-- The windows at both header cursors start with the serialized header. -/
theorem windows :
    (Footer.fileBytes source 0 (Page.headerWindowStop {} chunk 0)).toList =
      headerBytes ++ sourceList.drop 21 ∧
    (Footer.fileBytes source 27 (Page.headerWindowStop {} chunk 27)).toList =
      headerBytes ++ sourceList.drop 48 := by
  decide +kernel

theorem headersAdmitted : HeadersAdmitted {} source chunk := by
  intro found run
  rw [Page.HeaderWire.readChunk_wire chunkFrames] at run
  cases run
  obtain ⟨fields, wire, -⟩ := header_wire
  intro frame mem
  simp only [frames, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · unfold WindowAdmitted; dsimp only; rw [windows.1]; exact wire.not_reaches _
  · unfold WindowAdmitted; dsimp only; rw [windows.2]; exact wire.not_reaches _

/-- The reader's result alone gives the byte-level relation. -/
theorem chunkBytes_of_read : ChunkBytes table 0 {} source chunk 4 expected :=
  read_sound_bytes payload read headersAdmitted

/-- The first header with an `i8` field inside a `statistics` struct. -/
def i8Header : List UInt8 :=
  [0x15, 0x06, 0x15, 0x0c, 0x15, 0x0c, 0x5c,
    0x15, 0x04, 0x15, 0x02, 0x15, 0x04, 0x15, 0x00, 0x15, 0x04, 0x15, 0x00,
    0x2c, 0x13, 0x07, 0x00, 0x00,
    0x00]

def i8List : List UInt8 :=
  i8Header ++ [0x03, 0x01, 0x05, 0x00, 0x00, 0x00] ++
    headerBytes ++ [0x03, 0x02, 0x09, 0x00, 0x00, 0x00]

def i8Source : Silmaril.Formats.Bytes := Silmaril.Formats.Bytes.ofList i8List

def i8Chunk : Footer.Span := ⟨0, 58⟩

def i8Frames : List Page.Frame := [⟨header, ⟨0, 25⟩, ⟨25, 31⟩⟩, ⟨header, ⟨31, 52⟩, ⟨52, 58⟩⟩]

private def acceptsAs (target : List (Option Int32)) : Bool :=
  (match Page.readChunk {} i8Source i8Chunk with
    | .ok actual => actual == i8Frames
    | .error _ => false) &&
  (match readChunk payload limits {} 0 i8Source i8Chunk 4 with
    | .ok slots => slots == target
    | .error _ => false)

/-- Both readers accept the chunk, with the same slots as before. -/
example : acceptsAs expected = true := by decide +kernel

private theorem i32 {previous : Int} {byte octet : UInt8} {rest : List UInt8} (value : Int)
    (side : byte.toNat = 16 * 1 + 5 ∧ octet.toNat = zigzag value ∧ zigzag value < 128 ∧
      (-32768 ≤ previous + 1 ∧ previous + 1 < 32768) ∧ -2147483648 ≤ value ∧ value < 2147483648)
    (later : ReachesUnsupported .canonical (previous + (1 : Nat)) rest) :
    ReachesUnsupported .canonical previous (byte :: octet :: rest) :=
  .after (header := [byte]) (payload := [octet]) (value := .int .i32 value)
    (.short side.1 (by omega) (by simp [Value.tag]) side.2.2.2.1)
    (.int .i32 (VarintWire.single side.2.1 side.2.2.1) (by simp [Width.byteCount, Width.bits])
      side.2.2.2.2) later

theorem i8_reaches (rest : List UInt8) : ReachesUnsupported .canonical 0 (i8Header ++ rest) := by
  refine i32 3 (by decide) <| i32 6 (by decide) <| i32 6 (by decide) ?_
  refine .inside (header := [0x5c]) (id := 8) (.short (delta := 5) (by decide) (by decide)
    (by decide) (by decide)) ?_
  refine i32 2 (by decide) <| i32 1 (by decide) <| i32 2 (by decide) <| i32 0 (by decide) <|
    i32 2 (by decide) <| i32 0 (by decide) ?_
  refine .inside (header := [0x2c]) (id := 6 + (2 : Nat)) (.short (delta := 2) (by decide)
    (by decide) (by decide) (by decide)) ?_
  exact .here (header := [0x13]) (tag := 3) (.short (delta := 1) (by decide) (by decide)
    (by decide) (by decide)) (by simp [UnsupportedTag])

/-- The first parser window reaches an unsupported type, so admission fails. -/
theorem i8_not_admitted : ¬ HeadersAdmitted {} i8Source i8Chunk := by
  intro admitted
  have run : Page.readChunk {} i8Source i8Chunk = .ok i8Frames := by
    have accepted : acceptsAs expected = true := by decide +kernel
    unfold acceptsAs at accepted
    split at accepted
    · rename_i actual hread
      simp only [Bool.and_eq_true, beq_iff_eq] at accepted
      rw [hread, accepted.1]
    · simp at accepted
  have window : (Footer.fileBytes i8Source 0 (Page.headerWindowStop {} i8Chunk 0)).toList =
      i8Header ++ i8List.drop 25 := by decide +kernel
  exact admitted i8Frames run ⟨header, ⟨0, 25⟩, ⟨25, 31⟩⟩ (by simp [i8Frames])
    (window ▸ i8_reaches _)

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunkBytesConverseExamples
