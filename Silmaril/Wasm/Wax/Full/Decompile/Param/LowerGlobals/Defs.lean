module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFieldCtx.Defs

@[expose] public section

/-! # The globals pass's output on the constant template

`constTypesField remap` is the text type field the lowering writes for `type t_0 = fn() -> i32`:
the group with the single member `t_0`, a final function type `() → i32` lowered by the
production `Lower.funcType remap`. The equation is `lowerFields_globals_constAst` in
`LowerGlobals/Thms.lean`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The lowered type field of `t_0`. -/
def constTypesField (remap : String → String) : Target.Text.ModuleField :=
  .types #[(some "t_0", ⟨.func (Lower.funcType remap ⟨[], [.i32]⟩), none, true, none, none⟩)]

end Silmaril.Wasm.Wax.Full.Decompile.Param
