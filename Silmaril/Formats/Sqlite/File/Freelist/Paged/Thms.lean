module

public import Silmaril.Formats.Sqlite.File.Freelist.Paged.Defs
import Silmaril.Proofs.Formats.Sqlite.File.Freelist.Paged.Read

public section
namespace Silmaril.Formats.Sqlite.File

theorem FreelistTrunk.onPages_image (image : Image) (pos : 0 < image.header.pageSize) :
    FreelistTrunk.OnPages image.header image.pageCount image.pageRead = FreelistTrunk.At image :=
  Silmaril.Proofs.Formats.Sqlite.File.Freelist.Paged.trunk_image image pos

theorem freelist?_onPages {source : Bytes} {image : Image} (parsed : parse? source = some image)
    (fl : Freelist) :
    freelist? image = some fl ↔ Freelist.OnPages image.header image.pageCount image.pageRead fl :=
  Silmaril.Proofs.Formats.Sqlite.File.Freelist.Paged.freelist?_onPages parsed fl

/-- Only the supplied descriptor and page observations matter. -/
theorem freelist?_of_equiv {source : Bytes} {image : Image} (parsed : parse? source = some image)
    {read : PageRead} (same : PageRead.Equiv image.pageRead read) (fl : Freelist) :
    freelist? image = some fl ↔ Freelist.OnPages image.header image.pageCount read fl := by
  rw [← funext same, freelist?_onPages parsed]

/-- Agreement on logical pages identifies the descriptor and freelist result,
including refusal. Trailing physical pages may differ. -/
theorem Image.freelist_eq_of_pageRead_equiv {a b : Bytes} {left right : Image}
    (ha : parse? a = some left) (hb : parse? b = some right)
    (same : PageRead.Equiv left.pageRead right.pageRead) :
    left.header = right.header ∧ left.pageCount = right.pageCount ∧
      freelist? left = freelist? right :=
  Silmaril.Proofs.Formats.Sqlite.File.Freelist.Paged.image_equiv ha hb same

end Silmaril.Formats.Sqlite.File
