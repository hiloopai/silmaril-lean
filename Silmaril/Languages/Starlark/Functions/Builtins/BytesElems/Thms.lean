module

public import Silmaril.Languages.Starlark.Functions.Builtins.BytesElems.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringElems.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BytesElems

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.BytesElems

open Lists

/-- In order, one exact unsigned integer per original octet. -/
theorem cursor_exact (payload : Array UInt8) :
    (cursor payload).collect = payload.toList.map (fun octet => .scalar (.int octet.toNat)) :=
  byteOrdinalsSuffix_exact payload 0

theorem collects_iff (payload : Array UInt8) (out : Except Error (List Lists.Value)) :
    Collects payload out ↔ listItems payload = out :=
  Proofs.Languages.Starlark.Functions.Builtins.BytesElems.collects_iff payload out

theorem displays_iff (payload : Array UInt8) (out : Except Error Lists.Value) :
    Displays payload out ↔ render payload = out :=
  Proofs.Languages.Starlark.Functions.Builtins.BytesElems.displays_iff payload out

end Silmaril.Languages.Starlark.Functions.Builtins.BytesElems
