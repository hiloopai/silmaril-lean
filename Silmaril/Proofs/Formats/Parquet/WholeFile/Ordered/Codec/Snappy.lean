module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Snappy.Defs
import Silmaril.Formats.Parquet.PageBody.Thms
import Mathlib.Data.List.Forall2
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered.Codec

theorem enrichSnappy {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection} {α ε : Type}
    {binding : FlatColumn.Binding snapshot selection} {limits : Int32ByteArrayGroup.Limits}
    {decode : FlatColumn.DecodePage α ε} {index : Nat} {group : Footer.RowGroup}
    {slots : List (Option α)}
    (wire : CodecWire .snappy binding limits decode index group slots)
    (holds : ∀ metadata source frame out, metadata.codec = Payload.Codec.snappy.id →
      decode binding.leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok out →
      ∃ sizes version expanded,
        PageBody.Holds Payload.Codec.snappy.id sizes version (FlatColumn.frameBody source frame).toList expanded) :
    SnappyChunkWire binding limits decode index group slots := by
  obtain ⟨column, chunk, frames, pages, found, located, path, physical, count, codecEq, span, framed,
    declared, paged, flattened, length⟩ := wire
  exact ⟨column, chunk, frames, pages, found, located, path, physical, count, codecEq, span, framed,
    declared, paged.imp fun frame page checked =>
      ⟨checked, holds _ _ _ _ codecEq checked.2.1⟩, flattened, length⟩

theorem int32_snappy {snapshot : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding snapshot (Ordered.selection (name, .int32 layout))}
    {limits : Int32ByteArrayGroup.Limits} {index : Nat} {group : Footer.RowGroup}
    {slots : List (Option Int32)}
    (wire : CodecWire .snappy binding limits (decodeInt32 limits layout .snappy) index group slots) :
    SnappyChunkWire binding limits (decodeInt32 limits layout .snappy) index group slots :=
  enrichSnappy wire fun _ _ _ _ _ decoded => by
    obtain ⟨sizes, version, expanded, holds, _⟩ := PageBody.snappyInt32_decodePage_holds decoded
    exact ⟨sizes, version, expanded, holds⟩

theorem byteArray_snappy {snapshot : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding snapshot (Ordered.selection (name, .byteArray layout))}
    {limits : Int32ByteArrayGroup.Limits} {index : Nat} {group : Footer.RowGroup}
    {slots : List (Option Silmaril.Formats.Bytes)}
    (wire : CodecWire .snappy binding limits (Int32ByteArrayGroup.decodeByteArray limits layout)
      index group slots) :
    SnappyChunkWire binding limits (Int32ByteArrayGroup.decodeByteArray limits layout) index group slots :=
  enrichSnappy wire fun metadata _ _ _ codec decoded => by
    unfold Int32ByteArrayGroup.decodeByteArray at decoded
    obtain ⟨params, expanded, _, holds, _⟩ := PageBody.byteArray_decodePage_holds decoded (by
      intro c found
      rw [codec] at found
      cases Option.some.inj found
      trivial)
    exact ⟨_, _, expanded, codec ▸ holds⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec
