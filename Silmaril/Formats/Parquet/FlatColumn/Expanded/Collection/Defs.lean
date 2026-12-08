module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Defs
public import Silmaril.Formats.Parquet.PageBody.Collection.Body.Defs

/-! # Flat REQUIRED V2 PLAIN INT32 pages over a codec collection

Composes the codec framing of a stored page body (`PageBody.HoldsWith t`) with
the meaning of the expanded page (`Expanded.RequiredV2Int32`). Neither the
relation nor its parts mention a reader.

`RequiredV2PageWith t codecId sizes counts isCompressed stored slots` holds
when some expanded level prefix and value region satisfy both:

- `HoldsWith t codecId sizes (.v2 nulls rows repetitionBytes definitionBytes
  isCompressed) stored (.v2 levels values)`, with the V2 counts taken from
  `counts`: the stored body has the declared compressed size, the level prefix
  is stored raw, and the value suffix is a slice of `t` under
  `v2Codec codecId isCompressed` at the declared sizes less the prefix;
- `RequiredV2Int32 counts levels values slots`: no levels or nulls,
  `rows = numValues`, and a PLAIN INT32 value region with one value per slot.

`Thms.extents` derives every size: the stored body has `compressed` bytes,
the expanded value region has `uncompressed = 4 · numValues` bytes, and the
level prefix is empty.

`readRequiredV2 C …` is the readable counterpart for a caller-supplied checked
slice decoder `C`: `PageBody.bodyWith C`, then the exact post-expansion checker
`checkRequiredV2Int32`. `Thms.readRequiredV2_sound` proves its successes
satisfy the relation. Completeness is not claimed; it would need completeness
of `C`, which `Checked` does not provide. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- The V2 page version carrying `counts`. -/
def V2Counts.version (counts : V2Counts) (isCompressed : Option Bool) : ScalarPage.Version :=
  .v2 counts.nulls counts.rows counts.repetitionBytes counts.definitionBytes isCompressed

/-- A stored flat REQUIRED V2 PLAIN INT32 page under the codec collection `t`. -/
def RequiredV2PageWith (t : Lossless.Table Lossless.Bytes Int) (codecId : Int) (sizes : ScalarPage.Sizes)
    (counts : V2Counts) (isCompressed : Option Bool) (stored : List UInt8) (slots : List (Option Int32)) : Prop :=
  ∃ levels values,
    HoldsWith t codecId sizes (counts.version isCompressed) stored (.v2 levels values) ∧
      RequiredV2Int32 counts levels values slots

/-- Errors of the page reader: body framing and slices, a V1 result, or the PLAIN check. -/
inductive RequiredV2Error (ε : Type) where
  | body (reason : BodyError ε)
  | notV2
  | plain
  deriving Repr

/-- Read a stored flat REQUIRED V2 PLAIN INT32 page with a checked slice decoder. -/
def readRequiredV2 {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (codecId : Int) (sizes : ScalarPage.Sizes) (counts : V2Counts)
    (isCompressed : Option Bool) (stored : List UInt8) : Except (RequiredV2Error ε) (List (Option Int32)) :=
  match bodyWith C limits codecId sizes (counts.version isCompressed) stored with
  | .error reason => .error (.body reason)
  | .ok (.v1 _) => .error .notV2
  | .ok (.v2 levels values) =>
    match checkRequiredV2Int32 counts levels values with
    | some slots => .ok slots
    | none => .error .plain

end Silmaril.Formats.Parquet.FlatColumn.Expanded
