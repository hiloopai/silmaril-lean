module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash

/-- On the admitted text carrier, Go's byte equality is exact text equality. -/
theorem utf8_eq_iff (left right : String) : left.toUTF8 = right.toUTF8 ↔ left = right :=
  String.toByteArray_inj

end Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash
