module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Collection.Defs

/-! # Flat OPTIONAL V2 PLAIN INT32 pages over a codec collection

The optional counterpart of `RequiredV2PageWith`. It composes the codec framing
of a stored V2 page body (`PageBody.HoldsWith t`) with the meaning of the
expanded page (`Expanded.OptionalV2Int32`). Neither mentions a reader.

`OptionalV2PageWith t codecId sizes counts isCompressed stored slots` holds when
some expanded level prefix `levels` and value region `values` satisfy both:

- `HoldsWith t codecId sizes (counts.version isCompressed) stored (.v2 levels values)`.
  The stored body has the declared compressed size. Its first
  `repetitionBytes + definitionBytes` bytes are the **level prefix, stored raw**
  (never decompressed). Only the remaining **value suffix** is a slice of `t`
  under `v2Codec codecId isCompressed`, at the declared sizes less the prefix.
  The codec witness for the suffix is `t`'s.
- `OptionalV2Int32 counts levels values slots`: the raw prefix is the
  `Hybrid.Wire` definition-level stream, `nulls` counts the level-0 slots, and
  the expanded suffix is a PLAIN INT32 region consumed exactly by the present
  slots.

`Thms.optional_extents` relates the sizes: the stored body has `compressed`
bytes, the level prefix has `definitionBytes` bytes, and the declared
uncompressed size is `definitionBytes + 4 · (numValues - nulls)`.

`readOptionalV2 C …` is the readable counterpart for a caller-supplied checked
slice decoder `C`: `PageBody.bodyWith C`, then the exact checker
`checkOptionalV2Int32`. Soundness is `Thms.readOptionalV2_sound`. No
completeness is claimed. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- A stored flat OPTIONAL V2 PLAIN INT32 page under the codec collection `t`. -/
def OptionalV2PageWith (t : Lossless.Table Lossless.Bytes Int) (codecId : Int) (sizes : ScalarPage.Sizes)
    (counts : V2Counts) (isCompressed : Option Bool) (stored : List UInt8) (slots : List (Option Int32)) : Prop :=
  ∃ levels values,
    HoldsWith t codecId sizes (counts.version isCompressed) stored (.v2 levels values) ∧
      OptionalV2Int32 counts levels values slots

/-- Errors of the optional page reader. -/
inductive OptionalV2Error (ε : Type) where
  | body (reason : BodyError ε)
  | notV2
  | plain
  deriving Repr

/-- Read a stored flat OPTIONAL V2 PLAIN INT32 page with a checked slice decoder. -/
def readOptionalV2 {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (codecId : Int) (sizes : ScalarPage.Sizes) (counts : V2Counts)
    (isCompressed : Option Bool) (stored : List UInt8) : Except (OptionalV2Error ε) (List (Option Int32)) :=
  match bodyWith C limits codecId sizes (counts.version isCompressed) stored with
  | .error reason => .error (.body reason)
  | .ok (.v1 _) => .error .notV2
  | .ok (.v2 levels values) =>
    match checkOptionalV2Int32 counts levels values with
    | some slots => .ok slots
    | none => .error .plain

end Silmaril.Formats.Parquet.FlatColumn.Expanded
