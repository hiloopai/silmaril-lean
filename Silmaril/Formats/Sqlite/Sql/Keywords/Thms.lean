module

public import Silmaril.Formats.Sqlite.Sql.Keywords.Defs

/-! The SQLite keyword declaration is data-only; exactness theorems are inherited
from `Silmaril.Data.Keyword.Thms`. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Sql.Keywords

open Silmaril.Data.Keyword

/-- SQLite string recognition is recognition of the string's UTF-8 bytes. -/
theorem recognizesString_eq_bytes (s : String) :
    recognizesString s = sqlite.recognizesBytes (stringBytes s) := rfl

end Silmaril.Formats.Sqlite.Sql.Keywords
