module

public import Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BinaryRepr

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr

open Lists

theorem renders_iff (payload : Array UInt8) (out : Except Error Lists.Value) :
    Renders payload out ↔ render payload = out :=
  Proofs.Languages.Starlark.Functions.Builtins.BinaryRepr.renders_iff payload out

end Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr
