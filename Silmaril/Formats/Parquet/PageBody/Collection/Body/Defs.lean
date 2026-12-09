module

public import Silmaril.Formats.Parquet.PageBody.Collection.Defs
public import Silmaril.Formats.Parquet.ScalarPage.Defs

/-! # A checked page body from a checked slice decoder

`bodyWith C limits codecId sizes version stored` lifts a caller-supplied
checked slice decoder `C : Checked t ε` to a whole data page body, with the
page-version framing of `HoldsWith`:

- **V1.** The whole stored body is one codec slice under `codecId`, at the
  page's declared sizes (`limits.payloadBounds sizes 0`).
- **V2.** The repetition and definition level prefix
  (`repetitionBytes + definitionBytes`) must fit both declared sizes, and the
  stored body must have exactly the declared compressed length. The prefix is
  kept raw, uncompressed. The remaining suffix is one codec slice under
  `ScalarPage.v2Codec codecId isCompressed` (codec 0, the identity, when
  `is_compressed` is false), at both sizes reduced by the prefix.

Exact sizes and extents are checked here, or by `C` for each slice. Level
decoding, masks and value counts are not part of a page body: they belong to
the profile readers (`ScalarPage.prepare*`), which this does not change.
Repetition levels are allowed, as in `HoldsWith`. Soundness is
`Thms.bodyWith_sound`. Completeness is not claimed. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.PageBody

open Silmaril.Formats.Compression

/-- Errors of the body lift: framing, or the slice decoder's own error. -/
inductive BodyError (ε : Type) where
  | levelExtent
  | storedLength
  | slice (reason : ε)
  deriving Repr

/-- Decode one data page body with a checked slice decoder. -/
def bodyWith {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε) (limits : ScalarPage.Limits)
    (codecId : Int) (sizes : ScalarPage.Sizes) (version : ScalarPage.Version) (stored : List UInt8) :
    Except (BodyError ε) Expanded :=
  match version with
  | .v1 _ _ => (C.decode (limits.payloadBounds sizes 0) codecId stored).map Expanded.v1 |>.mapError .slice
  | .v2 _ _ repetitionBytes definitionBytes isCompressed =>
    let levelBytes := repetitionBytes + definitionBytes
    if sizes.compressed < levelBytes ∨ sizes.uncompressed < levelBytes then .error .levelExtent
    else if stored.length ≠ sizes.compressed then .error .storedLength
    else
      (C.decode (limits.payloadBounds sizes levelBytes) (ScalarPage.v2Codec codecId isCompressed)
        (stored.drop levelBytes)).map (Expanded.v2 (stored.take levelBytes)) |>.mapError .slice

end Silmaril.Formats.Parquet.PageBody
