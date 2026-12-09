module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPostFunc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs

@[expose] public section

/-! # The constant template's lowered function field

`constFuncField s` is the text function field of `constLowered s` (`Param/Compile/Defs.lean`):
`f_0` of type use `t_0` with the inline signature `() → i32`, no locals, the body
`i32.const s`, exported as `run`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The lowered function field of the constant template, with literal text `s`. -/
def constFuncField (s : String) : Target.Text.ModuleField :=
  .func (some "f_0") (some (.id "t_0"), some { params := #[], results := #[.i32] }) []
    [.const (.i32 s)] ["run"] none

end Silmaril.Wasm.Wax.Full.Decompile.Param
