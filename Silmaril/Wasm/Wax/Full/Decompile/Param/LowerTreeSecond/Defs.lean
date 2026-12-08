module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs

@[expose] public section

/-! # The type group of the operator-tree template -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The type group of `treeAst t e`. -/
def treeAstTypes (t : Silmaril.Wasm.IntType) : RecType :=
  [Convert.L (Convert.ident (Convert.typeName 0),
    (⟨.func ⟨[Convert.L (none, Convert.numType (.int t)),
        Convert.L (none, Convert.numType (.int t))],
      [Convert.numType (.int t)]⟩, none, true, none, none⟩ : SubType))]

end Silmaril.Wasm.Wax.Full.Decompile.Param
