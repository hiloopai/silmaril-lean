module

public import Silmaril.Formats.Parquet.PageBody.Collection.Body.Defs
import Silmaril.Proofs.Formats.Parquet.PageBody.Body

/-! A checked page body is sound: every success of `bodyWith C` satisfies
`HoldsWith t` for the page's codec, sizes and version, given only `C`'s slice
soundness. With the default collection, `holdsWith_table_iff` turns this into
`Holds`. Completeness is not claimed. -/

public section

namespace Silmaril.Formats.Parquet.PageBody

open Silmaril.Formats.Compression

/-- Every successful checked page body satisfies `HoldsWith`. -/
theorem bodyWith_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (codecId : Int) (sizes : ScalarPage.Sizes) (version : ScalarPage.Version)
    (stored : List UInt8) {e : Expanded} (h : bodyWith C limits codecId sizes version stored = .ok e) :
    HoldsWith t codecId sizes version stored e :=
  Proofs.Formats.Parquet.PageBody.Body.bodyWith_sound C limits codecId sizes version stored h

end Silmaril.Formats.Parquet.PageBody
