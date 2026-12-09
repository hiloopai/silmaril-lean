module

public import Silmaril.Formats.Parquet.PageBody.Table.Defs
public import Silmaril.Formats.Parquet.Payload.Defs

/-! # Page bodies over a codec collection

`PageBody.Holds` fixes the codec semantics to `Expands`. This module states
the same page-body relation for any **collection of abstract extensions**
`t : Lossless.Table Bytes Int` (codec id to relation), and keeps a
**checked implementation** separate from it.

- `SliceWith t codecId compressed uncompressed stored expanded`: the stored
  slice and its expansion have the declared exact sizes, and `t` relates them
  under `codecId`. An id that `t` does not bind relates nothing.
- `HoldsWith t` keeps `Holds`'s byte framing verbatim. In a V1 page the whole
  body is codec-covered. In a V2 page the repetition and definition level
  prefix is stored raw, and the value suffix uses `ScalarPage.v2Codec codecId
  isCompressed`: codec 0, the identity, when `is_compressed` is false. The size
  conditions are the same as in `Holds`.
- `Checked t` is a slice decoder together with a soundness witness: every
  success is a `SliceWith t` pair at the bounds' declared sizes. It is an
  implementation, not part of the collection. Completeness is not part of it.

The default collection is `PageBody.table`, whose bindings are `Expands` for
codec ids 0, 1, 2, 5, 6 and 7. `HoldsWith table` is `Holds` for every codec id
(`Thms.holdsWith_table_iff`), so unsupported ids (LZO, Brotli and unknown ids)
stay unsupported. The default checked dispatch is the existing payload decoder
`Payload.decode` (`Thms.payload`), unchanged. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.PageBody

open Silmaril.Formats.Compression

/-- A codec slice under a collection, of exact stored and expanded sizes. -/
def SliceWith (t : Lossless.Table Lossless.Bytes Int) (codecId : Int) (compressed uncompressed : Nat)
    (stored expanded : List UInt8) : Prop :=
  stored.length = compressed ∧ expanded.length = uncompressed ∧ t.Decodes codecId stored expanded

/-- One data page body under a collection, with `Holds`'s framing. -/
def HoldsWith (t : Lossless.Table Lossless.Bytes Int) (codecId : Int) (sizes : ScalarPage.Sizes)
    (version : ScalarPage.Version) (stored : List UInt8) : Expanded → Prop
  | .v1 body =>
    (∃ definitionEncoding repetitionEncoding, version = .v1 definitionEncoding repetitionEncoding) ∧
      SliceWith t codecId sizes.compressed sizes.uncompressed stored body
  | .v2 levels values =>
    ∃ nulls rows repetitionBytes definitionBytes isCompressed,
      version = .v2 nulls rows repetitionBytes definitionBytes isCompressed ∧
      repetitionBytes + definitionBytes ≤ sizes.compressed ∧
      repetitionBytes + definitionBytes ≤ sizes.uncompressed ∧
      levels.length = repetitionBytes + definitionBytes ∧
      ∃ encoded, stored = levels ++ encoded ∧
        SliceWith t (ScalarPage.v2Codec codecId isCompressed)
          (sizes.compressed - (repetitionBytes + definitionBytes))
          (sizes.uncompressed - (repetitionBytes + definitionBytes)) encoded values

/-- A checked slice decoder for a collection: every success is a related slice
at the declared sizes. -/
structure Checked (t : Lossless.Table Lossless.Bytes Int) (ε : Type) where
  decode : Payload.Bounds → Int → List UInt8 → Except ε (List UInt8)
  sound : ∀ bounds codecId input out, decode bounds codecId input = .ok out →
    SliceWith t codecId bounds.compressedSize bounds.expectedSize input out

end Silmaril.Formats.Parquet.PageBody
