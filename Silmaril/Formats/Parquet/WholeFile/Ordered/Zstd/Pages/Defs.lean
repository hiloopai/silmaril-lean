module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Defs
public import Silmaril.Formats.Parquet.PageBody.Defs

/-! Page-body evidence for ZSTD chunks of the uncompressed/Snappy/ZSTD point.

`ZstdChunkWire` is `Zstd.CodecWire .zstd` with every page additionally bound to
`PageBody.Holds` under codec 6. That gives the one-frame `Zstd.Format.Decodes`
relation on the exact stored body, with the V1/V2 level and size handling.
`Thms.lean` proves every ZSTD chunk of a derivation carries it, for both kinds. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd

open Silmaril.Formats.Parquet

def ZstdChunkWire {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection} {α ε : Type}
    (binding : FlatColumn.Binding snapshot selection) (limits : Limits)
    (decode : FlatColumn.DecodePage α ε) (index : Nat) (group : Footer.RowGroup)
    (slots : List (Option α)) : Prop :=
  FlatColumn.ColumnWireWith .zstd binding limits.base.column
    (fun metadata source frame out =>
      FlatColumn.CheckedCallbackWire .zstd limits.base.column decode binding.leaf metadata source frame out ∧
      ∃ sizes version expanded,
        PageBody.Holds Payload.Codec.zstd.id sizes version (FlatColumn.frameBody source frame).toList expanded)
    index group slots

end Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd
