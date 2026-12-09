module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Defs
public import Silmaril.Formats.Parquet.PageBody.Defs

/-! Page-body evidence for Snappy chunks of the per-chunk codec relation.

`SnappyChunkWire` is `Codec.CodecWire .snappy` with every page additionally
bound to `PageBody.Holds` under codec 1. `PageBody.Holds` gives the raw Snappy
grammar and denotation of the page's exact stored body, with the V1/V2 level
and size handling. `Thms.lean` proves that every Snappy chunk of a derivation
carries this evidence, for both kinds. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec

open Silmaril.Formats.Parquet

def SnappyChunkWire {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection} {α ε : Type}
    (binding : FlatColumn.Binding snapshot selection) (limits : Int32ByteArrayGroup.Limits)
    (decode : FlatColumn.DecodePage α ε) (index : Nat) (group : Footer.RowGroup)
    (slots : List (Option α)) : Prop :=
  FlatColumn.ColumnWireWith .snappy binding limits.column
    (fun metadata source frame out =>
      FlatColumn.CheckedCallbackWire .snappy limits.column decode binding.leaf metadata source frame out ∧
      ∃ sizes version expanded,
        PageBody.Holds Payload.Codec.snappy.id sizes version (FlatColumn.frameBody source frame).toList expanded)
    index group slots

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec
