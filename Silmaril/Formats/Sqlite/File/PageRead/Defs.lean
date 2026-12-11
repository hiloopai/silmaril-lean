module

public import Silmaril.Formats.Sqlite.File.Image.Defs
public import Silmaril.Prelude.Pages.Read.Defs

/-! # Full SQLite pages as observations

[SQLite database file format](https://www.sqlite.org/fileformat.html#pages).
The byte extent of a view is its visible length. The extent of the file bytes
is physical. An image instead projects its existing one-based logical pages,
including reserved bytes and the file header on page one.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File

universe u

/-- Explicit adapter for other view backends. No blanket instance over `View.Ops`. -/
abbrev View.byteSource (V : Type u) [View.Ops V] : PageRead.ByteSource V := ⟨View.byte?⟩

instance : PageRead.ByteSource View := View.byteSource View
instance : PageRead.Extent View := ⟨View.length⟩
instance : PageRead.ByteSource Bytes := ⟨fun bs i => bs.data[i]?⟩
instance : PageRead.Extent Bytes := ⟨Bytes.length⟩

/-- Materialize only the requested page. Reject zero width even on hand-built images. -/
def Image.pageRead (image : Image) : PageRead := fun number =>
  if image.header.pageSize = 0 then none
  else (image.page? number).map fun view => view.materialize.toList

/-- A different requested width cannot reinterpret the image or expose trailing pages. -/
instance : PageRead.Source Image where
  pages size image := if size = image.header.pageSize then image.pageRead else fun _ => none

end Silmaril.Formats.Sqlite.File
