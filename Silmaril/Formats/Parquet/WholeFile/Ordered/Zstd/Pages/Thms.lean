module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Pages.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Zstd.Pages

/-! Every ZSTD chunk of the uncompressed/Snappy/ZSTD point carries, page by
page, the one-frame ZSTD page-body relation. This holds for both kinds, for
any derivation. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd

open Silmaril.Formats.Parquet

theorem int32_zstd {snapshot : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding snapshot (Ordered.selection (name, .int32 layout))}
    {limits : Limits} {index : Nat} {group : Footer.RowGroup} {slots : List (Option Int32)}
    (wire : CodecWire .zstd binding limits (decodeInt32 limits layout .zstd) index group slots) :
    ZstdChunkWire binding limits (decodeInt32 limits layout .zstd) index group slots :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Zstd.int32_zstd wire

theorem byteArray_zstd {snapshot : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding snapshot (Ordered.selection (name, .byteArray layout))}
    {limits : Limits} {index : Nat} {group : Footer.RowGroup}
    {slots : List (Option Silmaril.Formats.Bytes)}
    (wire : CodecWire .zstd binding limits (decodeByteArray limits layout .zstd) index group slots) :
    ZstdChunkWire binding limits (decodeByteArray limits layout .zstd) index group slots :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Zstd.byteArray_zstd wire

end Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd
