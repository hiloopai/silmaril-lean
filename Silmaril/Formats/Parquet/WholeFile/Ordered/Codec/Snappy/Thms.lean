module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Snappy.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.Snappy

/-! Every Snappy chunk of the per-chunk codec relation carries, page by page,
the independently specified raw Snappy page-body relation. This holds for both
INT32 and BYTE_ARRAY leaves, for any derivation. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec

open Silmaril.Formats.Parquet

/-- An INT32 Snappy chunk's pages each satisfy `PageBody.Holds` under codec 1. -/
theorem int32_snappy {snapshot : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding snapshot (Ordered.selection (name, .int32 layout))}
    {limits : Int32ByteArrayGroup.Limits} {index : Nat} {group : Footer.RowGroup}
    {slots : List (Option Int32)}
    (wire : CodecWire .snappy binding limits (decodeInt32 limits layout .snappy) index group slots) :
    SnappyChunkWire binding limits (decodeInt32 limits layout .snappy) index group slots :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.int32_snappy wire

/-- A BYTE_ARRAY Snappy chunk's pages each satisfy `PageBody.Holds` under codec 1. -/
theorem byteArray_snappy {snapshot : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding snapshot (Ordered.selection (name, .byteArray layout))}
    {limits : Int32ByteArrayGroup.Limits} {index : Nat} {group : Footer.RowGroup}
    {slots : List (Option Silmaril.Formats.Bytes)}
    (wire : CodecWire .snappy binding limits (Int32ByteArrayGroup.decodeByteArray limits layout)
      index group slots) :
    SnappyChunkWire binding limits (Int32ByteArrayGroup.decodeByteArray limits layout) index group slots :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.byteArray_snappy wire

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec
