module

public import Silmaril.Formats.Sqlite.File.Image.Defs

/-! SQLite's persistent database page array.

This compatibility header re-exports the factored view/header/page/image
modules.  Existing concrete APIs (`View`, `Header`, `Image`, `parse?`,
`Image.page?`, `Image.usablePage?`, freelist and pointer-map readers) keep their
names; generic operational interfaces live under `View.Ops`, `Page.Ops`, and
`Image.Ops`.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File

end Silmaril.Formats.Sqlite.File
