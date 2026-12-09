module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Defs
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Defs

/-! # Byte-bound required V2 column chunks

`ChunkBytes` binds the required V2 chunk relation to the source bytes: its
frames are the byte-bound V2 chain that `Page.readChunk` can reconstruct from
serialized Compact headers. This is a directional source-bound contract; the
required page decoder intentionally supplies soundness, not completeness.
-/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- A required V2 chunk whose framed pages are bound to their source headers. -/
def ChunkBytes (t : Lossless.Table Lossless.Bytes Int) (codecId : Int)
    (framing : Page.Limits) (source : Silmaril.Formats.Bytes) (chunk : Footer.Span)
    (numRows : Nat) (slots : List (Option Int32)) : Prop :=
  ∃ (frames : List Page.Frame) (pages : List (List (Option Int32))),
    Page.HeaderWire.ChunkFrames framing source chunk frames ∧
    List.Forall₂ (FramePage t codecId source) frames pages ∧
    slots = pages.flatten ∧ slots.length = numRows

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
