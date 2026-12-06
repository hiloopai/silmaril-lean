module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.Lit.Thms

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse

open Silmaril.Wasm.Wax.Full

/-- The non-negative i32 literal token window consumed by the first CTree leaf theorem. -/
def i32LitKinds (b : BitVec 32) : List Token :=
  [.int (toString b.toInt.natAbs)]

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse
