module

public import Silmaril.Formats.Parquet.PageBody.Collection.Complete.Defs
public import Silmaril.Formats.Parquet.PageBody.Collection.Thms
import Silmaril.Proofs.Formats.Parquet.PageBody.Complete

/-! Completeness of checked page bodies under a slice-decoder completeness
contract, and the default payload decoder's contract. -/

public section

namespace Silmaril.Formats.Parquet.PageBody

open Silmaril.Formats.Compression

/-- Under a completeness contract and admission of its one slice, every related
page body is read by `bodyWith`. The V2 level prefix stays raw, and the suffix
codec is `v2Codec` (UNCOMPRESSED when `is_compressed` is false). -/
theorem bodyWith_complete {t : Lossless.Table Lossless.Bytes Int} {ε : Type} {C : Checked t ε}
    {admit : Payload.Bounds → Int → Prop} (complete : C.CompleteOn admit) {limits : ScalarPage.Limits}
    {codecId : Int} {sizes : ScalarPage.Sizes} {version : ScalarPage.Version} {stored : List UInt8}
    {e : Expanded} (admits : BodyAdmits admit limits codecId sizes version)
    (h : HoldsWith t codecId sizes version stored e) :
    bodyWith C limits codecId sizes version stored = .ok e :=
  Proofs.Formats.Parquet.PageBody.Complete.bodyWith_complete complete admits h

/-- The default payload decoder is complete for UNCOMPRESSED and LZ4_RAW within its byte caps. -/
theorem payload_completeOn : payload.CompleteOn payloadAdmits :=
  Proofs.Formats.Parquet.PageBody.Complete.payload_completeOn

end Silmaril.Formats.Parquet.PageBody
