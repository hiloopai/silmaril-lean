module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Collection.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Defs
public import Silmaril.Formats.Parquet.Page.Defs

/-! # Column chunks of flat REQUIRED V2 PLAIN INT32 pages over a codec collection

Lifts `RequiredV2PageWith` from one page to the framed pages of one column
chunk.

**Page metadata from the framed headers.** `pageMeta header` projects the
declared sizes, the V2 counts and the `is_compressed` flag from a V2 data page
header whose encoding is PLAIN (0). Every other page kind (V1 data, dictionary,
index and other skipped pages) and every other encoding gives `none`. The
reader **rejects** such pages, and the relation admits none: they are not
filtered out.

**Relation.** `RequiredV2ChunkWith t codecId source chunk numRows slots` holds
when:

- the chunk is inside the source, and its frames are a contiguous `Page.Chain`
  from `chunk.start` to `chunk.stop`: the existing declarative framing of
  headers and payloads;
- each frame is a V2 PLAIN page (`pageMeta`) whose exact payload bytes
  (`FlatColumn.frameBody`) satisfy `RequiredV2PageWith t` with the projected
  metadata, giving that page's slots;
- the slots are the pages' slots concatenated, and there are `numRows` of them.

**Reader.** `readRequiredV2Chunk C …` reads the frames with `Page.readChunk`,
reads each frame with `readRequiredV2 C`, rejects unsupported pages, and
checks the row count. Its soundness is `Thms.readRequiredV2Chunk_sound`, and
`Thms.slots_length` relates the slot count to the pages' declared value and row
counts. No completeness is claimed. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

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

/-- One framed page under the codec collection, with its slots. -/
def FramePage (t : Lossless.Table Lossless.Bytes Int) (codecId : Int) (source : Silmaril.Formats.Bytes)
    (frame : Page.Frame) (slots : List (Option Int32)) : Prop :=
  ∃ m, pageMeta frame.value = some m ∧
    RequiredV2PageWith t codecId m.sizes m.counts (some m.isCompressed)
      (FlatColumn.frameBody source frame).toList slots

/-- One column chunk of flat REQUIRED V2 PLAIN INT32 pages under the codec collection. -/
def RequiredV2ChunkWith (t : Lossless.Table Lossless.Bytes Int) (codecId : Int) (source : Silmaril.Formats.Bytes)
    (chunk : Footer.Span) (numRows : Nat) (slots : List (Option Int32)) : Prop :=
  ∃ (frames : List Page.Frame) (pages : List (List (Option Int32))),
    chunk.start ≤ chunk.stop ∧ chunk.stop ≤ source.length ∧
    Page.Chain chunk chunk.start chunk.stop frames ∧
    List.Forall₂ (FramePage t codecId source) frames pages ∧
    slots = pages.flatten ∧ slots.length = numRows

/-- Errors of the chunk reader. -/
inductive ChunkError (ε : Type) where
  | framing (reason : Page.Error)
  | unsupportedPage (offset : Nat) (kind : Page.Kind)
  | page (offset : Nat) (reason : RequiredV2Error ε)
  | rowCount (expected actual : Nat)
  deriving Repr

/-- Read one framed page, rejecting unsupported kinds and encodings. -/
def readFrame {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε) (limits : ScalarPage.Limits)
    (codecId : Int) (source : Silmaril.Formats.Bytes) (frame : Page.Frame) :
    Except (ChunkError ε) (List (Option Int32)) :=
  match pageMeta frame.value with
  | none => .error (.unsupportedPage frame.header.start frame.value.kind)
  | some m =>
    (readRequiredV2 C limits codecId m.sizes m.counts (some m.isCompressed)
      (FlatColumn.frameBody source frame).toList).mapError (.page frame.header.start)

/-- Read one column chunk of flat REQUIRED V2 PLAIN INT32 pages. -/
def readRequiredV2Chunk {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (framing : Page.Limits) (codecId : Int) (source : Silmaril.Formats.Bytes)
    (chunk : Footer.Span) (numRows : Nat) : Except (ChunkError ε) (List (Option Int32)) :=
  match Page.readChunk framing source chunk with
  | .error reason => .error (.framing reason)
  | .ok frames =>
    match frames.mapM (readFrame C limits codecId source) with
    | .error reason => .error reason
    | .ok pages =>
      if pages.flatten.length = numRows then .ok pages.flatten
      else .error (.rowCount numRows pages.flatten.length)

end Silmaril.Formats.Parquet.FlatColumn.Expanded
