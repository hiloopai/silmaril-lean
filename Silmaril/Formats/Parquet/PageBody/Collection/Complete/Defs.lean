module

public import Silmaril.Formats.Parquet.PageBody.Collection.Body.Defs

/-! # Completeness contracts for checked slice decoders

`Checked` carries only soundness. Completeness is a separate, caller-supplied
contract with explicit admission limits:

- `Checked.CompleteOn C admit`: for every slice the caller admits
  (`admit bounds codecId`), every `SliceWith t` pair at the bounds' declared
  sizes is accepted by `C.decode`. The admission predicate carries the
  decoder's own resource limits. For the default payload decoder these are the
  byte caps and the codecs it decodes completely (`Thms.payload_completeOn`).
- `BodyAdmits admit limits codecId sizes version`: admission of exactly the one
  slice that `PageBody.bodyWith` decodes. For a V1 page that is the whole body
  under `codecId`. For a V2 page it is the value suffix after the raw
  repetition and definition prefix, under `ScalarPage.v2Codec codecId
  isCompressed`, which is codec 0 (UNCOMPRESSED) when `is_compressed` is false.

`Thms.bodyWith_complete` shows that under these two premises every `HoldsWith t`
body is read by `bodyWith C`, with no premise of reader success. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.PageBody

open Silmaril.Formats.Compression

/-- The checked decoder accepts every admitted related slice. -/
def Checked.CompleteOn {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (admit : Payload.Bounds → Int → Prop) : Prop :=
  ∀ bounds codecId input out, admit bounds codecId →
    SliceWith t codecId bounds.compressedSize bounds.expectedSize input out → C.decode bounds codecId input = .ok out

/-- Admission of the slice `bodyWith` decodes for a page version. -/
def BodyAdmits (admit : Payload.Bounds → Int → Prop) (limits : ScalarPage.Limits) (codecId : Int)
    (sizes : ScalarPage.Sizes) : ScalarPage.Version → Prop
  | .v1 _ _ => admit (limits.payloadBounds sizes 0) codecId
  | .v2 _ _ repetitionBytes definitionBytes isCompressed =>
    admit (limits.payloadBounds sizes (repetitionBytes + definitionBytes)) (ScalarPage.v2Codec codecId isCompressed)

/-- The default payload decoder's admission: UNCOMPRESSED or LZ4_RAW within its byte caps. -/
def payloadAdmits (bounds : Payload.Bounds) (codecId : Int) : Prop :=
  (codecId = 0 ∨ codecId = 7) ∧ bounds.compressedSize ≤ bounds.compressedLimit ∧
    bounds.expectedSize ≤ bounds.outputLimit

end Silmaril.Formats.Parquet.PageBody
