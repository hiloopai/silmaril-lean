module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Collection.Complete.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Defs
public import Silmaril.Formats.Parquet.Page.Defs

/-! # Column chunks of flat OPTIONAL V2 PLAIN INT32 pages over a codec collection

Lifts `OptionalV2PageWith` from one page to the framed pages of one column
chunk.

**Frames are an explicit argument.** The page layer relates frames to the
chunk's byte spans declaratively (`Page.Chain`), but it has no declarative
relation from a frame's header bytes to its parsed `Page.Header`. So
`ChunkPages … frames …` is stated for given frames. The reader connects it to
the actual framing: its successes relate the frames `Page.readChunk` produced
(`Thms.read_sound`), and its completeness takes that framing outcome as an
explicit premise (`Thms.read_complete`).

- `pageMeta header`: sizes, V2 counts and `is_compressed` of a V2 data page
  with PLAIN encoding (0). Every other page kind or encoding gives `none`, and
  such frames are rejected, not filtered.
- `FramePage t codecId source frame slots`: the frame's exact payload satisfies
  `OptionalV2PageWith t` under its projected metadata.
- `ChunkPages t codecId source chunk frames numRows slots`: the chunk lies in
  the source, the frames are a contiguous `Page.Chain` over it, the pages relate
  in order with their nullable slots, and the slots are their concatenation,
  numbering `numRows`.

`readChunk C …` reads frames with `Page.readChunk`, each page with
`readOptionalV2 C`, and checks the row count. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.FlatColumn.Expanded

/-- Projected metadata of a V2 PLAIN data page header. -/
structure PageMeta where
  sizes : ScalarPage.Sizes
  counts : V2Counts
  isCompressed : Bool
  deriving DecidableEq, Repr

/-- The metadata of a V2 PLAIN data page, or `none` for any other page kind or encoding. -/
def pageMeta (header : Page.Header) : Option PageMeta :=
  match header.kind with
  | .dataV2 h =>
    if h.encoding = 0 then
      some ⟨⟨header.compressedSize, header.uncompressedSize⟩,
        ⟨h.numValues, h.numNulls, h.numRows, h.repetitionBytes, h.definitionBytes⟩, h.isCompressed⟩
    else none
  | _ => none

/-- One framed optional page under the codec collection, with its slots. -/
def FramePage (t : Lossless.Table Lossless.Bytes Int) (codecId : Int) (source : Silmaril.Formats.Bytes)
    (frame : Page.Frame) (slots : List (Option Int32)) : Prop :=
  ∃ m, pageMeta frame.value = some m ∧
    OptionalV2PageWith t codecId m.sizes m.counts (some m.isCompressed)
      (FlatColumn.frameBody source frame).toList slots

/-- The optional pages of one column chunk, for given frames. -/
def ChunkPages (t : Lossless.Table Lossless.Bytes Int) (codecId : Int) (source : Silmaril.Formats.Bytes)
    (chunk : Footer.Span) (frames : List Page.Frame) (numRows : Nat) (slots : List (Option Int32)) : Prop :=
  chunk.start ≤ chunk.stop ∧ chunk.stop ≤ source.length ∧
    Page.Chain chunk chunk.start chunk.stop frames ∧
    ∃ pages : List (List (Option Int32)),
      List.Forall₂ (FramePage t codecId source) frames pages ∧ slots = pages.flatten ∧ slots.length = numRows

/-- Errors of the optional chunk reader. -/
inductive ChunkError (ε : Type) where
  | framing (reason : Page.Error)
  | unsupportedPage (offset : Nat) (kind : Page.Kind)
  | page (offset : Nat) (reason : OptionalV2Error ε)
  | rowCount (expected actual : Nat)
  deriving Repr

/-- Read one framed optional page, rejecting unsupported kinds and encodings. -/
def readFrame {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε) (limits : ScalarPage.Limits)
    (codecId : Int) (source : Silmaril.Formats.Bytes) (frame : Page.Frame) :
    Except (ChunkError ε) (List (Option Int32)) :=
  match pageMeta frame.value with
  | none => .error (.unsupportedPage frame.header.start frame.value.kind)
  | some m =>
    (readOptionalV2 C limits codecId m.sizes m.counts (some m.isCompressed)
      (FlatColumn.frameBody source frame).toList).mapError (.page frame.header.start)

/-- Read the pages of framed frames, then check the row count. -/
def readPages {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε) (limits : ScalarPage.Limits)
    (codecId : Int) (source : Silmaril.Formats.Bytes) (frames : List Page.Frame) (numRows : Nat) :
    Except (ChunkError ε) (List (Option Int32)) :=
  match frames.mapM (readFrame C limits codecId source) with
  | .error reason => .error reason
  | .ok pages =>
    if pages.flatten.length = numRows then .ok pages.flatten
    else .error (.rowCount numRows pages.flatten.length)

/-- Read one column chunk of flat optional V2 PLAIN INT32 pages. -/
def readChunk {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε) (limits : ScalarPage.Limits)
    (framing : Page.Limits) (codecId : Int) (source : Silmaril.Formats.Bytes) (chunk : Footer.Span)
    (numRows : Nat) : Except (ChunkError ε) (List (Option Int32)) :=
  match Page.readChunk framing source chunk with
  | .error reason => .error (.framing reason)
  | .ok frames => readPages C limits codecId source frames numRows

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk
