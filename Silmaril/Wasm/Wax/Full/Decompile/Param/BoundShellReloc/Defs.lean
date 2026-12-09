module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Defs

@[expose] public section

/-! # The function field of the bound two-parameter module -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

/-- The function field of `boundModuleAst t ws`. -/
def boundField (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) : Located (ModuleField Loc) :=
  Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some (treeSign t)) (none, ws) [Convert.stringAttr "export" "run"])

end Silmaril.Wasm.Wax.Full.Decompile.Param
