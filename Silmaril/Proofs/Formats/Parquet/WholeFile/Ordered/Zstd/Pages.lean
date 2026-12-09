module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Pages.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Thms
import Silmaril.Formats.Parquet.PageBody.Thms
import Mathlib.Data.List.Forall2
import Silmaril.Formats.Parquet.FlatColumn.Zstd.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Zstd

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd

theorem enrichZstd {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection} {α ε : Type}
    {binding : FlatColumn.Binding snapshot selection} {limits : Ordered.Zstd.Limits}
    {decode : FlatColumn.DecodePage α ε} {index : Nat} {group : Footer.RowGroup}
    {slots : List (Option α)}
    (wire : CodecWire .zstd binding limits decode index group slots)
    (holds : ∀ metadata source frame out,
      decode binding.leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok out →
      ∃ sizes version expanded,
        PageBody.Holds Payload.Codec.zstd.id sizes version (FlatColumn.frameBody source frame).toList expanded) :
    ZstdChunkWire binding limits decode index group slots := by
  obtain ⟨column, chunk, frames, pages, found, located, path, physical, count, codecEq, span, framed,
    declared, paged, flattened, length⟩ := wire
  exact ⟨column, chunk, frames, pages, found, located, path, physical, count, codecEq, span, framed,
    declared, paged.imp fun frame page checked => ⟨checked, holds _ _ _ _ checked.2.1⟩, flattened, length⟩

theorem int32_zstd {snapshot : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding snapshot (Ordered.selection (name, .int32 layout))}
    {limits : Ordered.Zstd.Limits} {index : Nat} {group : Footer.RowGroup}
    {slots : List (Option Int32)}
    (wire : CodecWire .zstd binding limits (decodeInt32 limits layout .zstd) index group slots) :
    ZstdChunkWire binding limits (decodeInt32 limits layout .zstd) index group slots :=
  enrichZstd wire fun metadata source frame _ decoded => by
    cases page : FlatColumn.Zstd.decodePage limits.zstd layout binding.leaf metadata frame.value
        (FlatColumn.frameBody source frame) with
    | error _ => simp [decodeInt32, page, Except.mapError] at decoded
    | ok out =>
      obtain ⟨params, expanded, _, holds, _⟩ := PageBody.zstd_decodePage_holds page
      obtain ⟨codec, _⟩ := FlatColumn.Zstd.decodePage_sound page
      rw [codec] at holds
      exact ⟨_, _, expanded, holds⟩

theorem byteArray_zstd {snapshot : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding snapshot (Ordered.selection (name, .byteArray layout))}
    {limits : Ordered.Zstd.Limits} {index : Nat} {group : Footer.RowGroup}
    {slots : List (Option Silmaril.Formats.Bytes)}
    (wire : CodecWire .zstd binding limits (decodeByteArray limits layout .zstd) index group slots) :
    ZstdChunkWire binding limits (decodeByteArray limits layout .zstd) index group slots :=
  enrichZstd wire fun metadata source frame _ decoded => by
    cases page : decodeByteArrayZstd limits layout binding.leaf metadata frame.value
        (FlatColumn.frameBody source frame) with
    | error _ => simp [decodeByteArray, page, Except.mapError] at decoded
    | ok out =>
      obtain ⟨params, levels, prepared, values, _, codec, _, _, wire, _⟩ :=
        Ordered.Zstd.decodeByteArrayZstd_sound page
      obtain ⟨expanded, holds⟩ := PageBody.zstdPrepared_holds wire
      exact ⟨_, _, expanded, holds⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Zstd
