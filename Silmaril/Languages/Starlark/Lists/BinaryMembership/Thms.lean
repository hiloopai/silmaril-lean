module

public import Silmaril.Languages.Starlark.Lists.BinaryMembership.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.BinaryMembership

public section

namespace Silmaril.Languages.Starlark.Lists.BinaryMembership

theorem search_iff (target needle : Array UInt8) : search target needle = true ↔ Factor target needle :=
  Proofs.Languages.Starlark.Lists.BinaryMembership.search_iff target needle

theorem contains_iff (target : Array UInt8) (needle : Value) (out : Except Error Bool) :
    Contains target needle out ↔ contains target needle = out :=
  Proofs.Languages.Starlark.Lists.BinaryMembership.contains_iff target needle out

end Silmaril.Languages.Starlark.Lists.BinaryMembership
