module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Thms
public import Silmaril.Formats.Parquet.PageBody.Collection.Thms

/-! A kernel-only two-page optional chunk, at the relation level.

A 14-byte source holds two framed V2 PLAIN pages in an UNCOMPRESSED (0)
column. Each frame has a one-byte header span. The frames are given, as the
relation states them for given frames, and no header bytes are parsed. Each
page has two slots:

- page 1: levels `1 0` (`03 01`), value `5`, so slots `5, null`;
- page 2: levels `0 1` (`03 02`), value `9`, so slots `null, 9`.

The page reads are evaluated by the kernel through the default `payload`, and
the chain is proved from its span constraints. The chunk relation and its
counts follow: 4 rows, 2 nulls. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunkExamples

open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.FlatColumn.Expanded
open Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

/-- Header span, then page 1's body, then header span, then page 2's body. -/
def source : Silmaril.Formats.Bytes :=
  Silmaril.Formats.Bytes.ofList [0xAA, 0x03, 0x01, 0x05, 0x00, 0x00, 0x00, 0xBB, 0x03, 0x02, 0x09, 0x00, 0x00, 0x00]

/-- Both pages' header: 6 stored and expanded bytes, 2 values, 1 null, 2 rows,
PLAIN, 2 definition bytes, no repetition bytes. -/
def header : Page.Header := ⟨6, 6, none, .dataV2 ⟨2, 1, 2, 0, 2, 0, true⟩⟩

/-- The two frames. -/
def frames : List Page.Frame := [⟨header, ⟨0, 1⟩, ⟨1, 7⟩⟩, ⟨header, ⟨7, 8⟩, ⟨8, 14⟩⟩]

/-- The chunk's span. -/
def chunk : Footer.Span := ⟨0, 14⟩

/-- Limits large enough for the example. -/
def limits : ScalarPage.Limits := ⟨1024, 1024, ⟨64, 64⟩, 1024⟩

/-- The expected slots. -/
def expected : List (Option Int32) := [some 5, none, none, some 9]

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

/-- The frames form a contiguous chain over the chunk. -/
theorem chain : Page.Chain chunk chunk.start chunk.stop frames :=
  .cons ⟨by decide, rfl, by decide, rfl, rfl, by decide⟩
    (.cons ⟨by decide, rfl, by decide, rfl, rfl, by decide⟩ (.nil 14))

/-- The two-page chunk relation. -/
theorem chunkPages : ChunkPages table 0 source chunk frames 4 expected :=
  ⟨by decide, by decide, chain, readPages_sound payload limits 0 source frames 4 pages⟩

/-- 4 rows, and 2 absent slots. -/
theorem counts : expected.length = 4 ∧ expected.count none = 2 := by decide

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunkExamples
