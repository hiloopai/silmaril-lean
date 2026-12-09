module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs

@[expose] public section

/-! # Named parts of the decompiler witnesses' function fields -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The signature of `treeField t e`. -/
def treeSign (t : Silmaril.Wasm.IntType) : FuncType :=
  ⟨[Convert.L (some (Convert.ident (Convert.localName 0)), Convert.numType (.int t)),
    Convert.L (some (Convert.ident (Convert.localName 1)), Convert.numType (.int t))],
   [Convert.numType (.int t)]⟩

/-- The function field of `constAst b`. -/
def constAstFuncField (b : BitVec 32) : Located (ModuleField Loc) :=
  Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i32]⟩) (none, [Convert.intLit .i32 b]) [Convert.stringAttr "export" "run"])

end Silmaril.Wasm.Wax.Full.Decompile.Param
