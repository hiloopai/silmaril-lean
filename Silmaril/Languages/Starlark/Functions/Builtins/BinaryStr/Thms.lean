module

public import Silmaril.Languages.Starlark.Functions.Builtins.BinaryStr.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BinaryStr

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

theorem BinaryStr.converts_iff (payload : Array UInt8) (out : Except Error Lists.Value) :
    BinaryStr.Converts payload out ↔ BinaryStr.convert payload = out :=
  Proofs.Languages.Starlark.Functions.Builtins.converts_iff payload out

theorem callStringRenders_iff (heap : Heap) (kind : StringRender) (value : Lists.Value)
    (out : Except Error Lists.Value) :
    CallStringRenders heap kind value out ↔ stringRenderCallIn heap kind value = out :=
  Proofs.Languages.Starlark.Functions.Builtins.callStringRenders_iff heap kind value out

/-- At the reached call boundary no heap, bindings, slots or guards change. -/
theorem stringRenderCallAt_eq_of_renders {kind : StringRender} {value : Lists.Value}
    {out : Except Error Lists.Value} (state : State) (ran : CallStringRenders state.heap kind value out) :
    stringRenderCallAt kind value state = fromExcept out state := by
  rw [stringRenderCallAt, (callStringRenders_iff ..).mp ran]

end Silmaril.Languages.Starlark.Functions.Builtins
