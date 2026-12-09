module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

/-! # The lowering driver's environment for the constant template

The type and module environment that `Lower.collectEnv` computes for `constAst b` (for every
`b`): the declared function type `t_0 : () → i32`, then the synthesized `<string>` type, each in
its own recursion group, and the function `f_0` of signature `() → i32`. Stated by hand; the
equation is `collectEnv_constAst` in `LowerDriver/Thms.lean`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The declared type `t_0`: a final function type `() → i32`. -/
def constTypeT0 : SubType := ⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩

/-- The types `collectEnv` returns for `constAst b`. -/
def constEnvTypes : List (String × SubType) :=
  [("t_0", constTypeT0), ("<string>", Lower.stringType)]

/-- The module environment `collectEnv` returns for `constAst b`. -/
def constEnv : Elab.ModuleEnv where
  types := constEnvTypes
  recGroups := [["t_0"], ["<string>"]]
  functions := [("f_0", Lower.sigOf ⟨[], [.i32]⟩)]

end Silmaril.Wasm.Wax.Full.Decompile.Param
