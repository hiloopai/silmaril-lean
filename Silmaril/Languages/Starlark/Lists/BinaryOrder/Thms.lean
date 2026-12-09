module

public import Silmaril.Languages.Starlark.Lists.BinaryOrder.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.BinaryOrder

public section

namespace Silmaril.Languages.Starlark.Lists.BinaryOrder

theorem compares_iff (left right : Array UInt8) (ord : Ordering) :
    Compares left.toList right.toList ord ↔ compareBytes left right = ord :=
  Proofs.Languages.Starlark.Lists.BinaryOrder.compares_iff left right ord

end Silmaril.Languages.Starlark.Lists.BinaryOrder
