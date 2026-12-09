module

public import Silmaril.Languages.Starlark.Functions.Builtins.BytesConstruction.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BytesConstruction

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

theorem transcodesBytes_iff (cursor : RuneCursor) (bytes : List UInt8) :
    TranscodesBytes cursor bytes ↔ transcodeBytes cursor = bytes.toArray :=
  Proofs.Languages.Starlark.Functions.Builtins.BytesConstruction.transcodesBytes_iff cursor bytes

theorem readsByte_iff (index : Nat) (value : Lists.Value) (out : Except Error UInt8) :
    ReadsByte index value out ↔ bytesElement index value = out :=
  Proofs.Languages.Starlark.Functions.Builtins.BytesConstruction.readsByte_iff index value out

theorem scansBytes_iff (fuel : Nat) (cursor : Cursor) (index : Nat) (out : Except Error (List UInt8)) :
    ScansBytes fuel cursor index out ↔ scanBytes fuel cursor index [] = out.map List.toArray :=
  Proofs.Languages.Starlark.Functions.Builtins.BytesConstruction.scansBytes_iff fuel cursor index out

theorem buildsBytes_iff (state : State) (source : Lists.Value) (out : Outcome Lists.Value) :
    BuildsBytes state source out ↔ bytesAt source state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.BytesConstruction.buildsBytes_iff state source out

theorem bytesCalls_iff (state : State) (actual : Actual) (out : Outcome Lists.Value) :
    BytesCalls state actual out ↔ bytesCall actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.BytesConstruction.bytesCalls_iff state actual out

/-- In particular, restoring the private cursor preserves duplicate outer
iterator guards and the frame, with no heap modification or allocation. -/
theorem bytesCall_state (state : State) (actual : Actual) : finishState (bytesCall actual state) = state :=
  Proofs.Languages.Starlark.Functions.Builtins.BytesConstruction.bytesCall_state state actual

end Silmaril.Languages.Starlark.Functions.Builtins
