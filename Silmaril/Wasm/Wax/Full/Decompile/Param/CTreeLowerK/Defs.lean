module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs

/-! # Constant trees as call-free `KTree`s

A constant tree `CTree t` (parameters, literals and binary operators, rotations included) is a
`KTree t` without calls. `CTree.toK` is that embedding. It has the same Wax expression and the
same lowered code (`CTreeLowerK.Thms`). So the `KTree` elaboration (`KTreesBodyElab`) and
typed-body lowering (`KTreesLowerBody`, `KTreesLowerBridge`) apply to constant-tree bodies, in
any single-function driver.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- A constant tree as a call-free `KTree`. -/
def CTree.toK {t : Silmaril.Wasm.IntType} : CTree t → KTree t
  | .param k => .param k
  | .lit b => .lit b
  | .bin o a b => .bin o a.toK b.toK

end Silmaril.Wasm.Wax.Full.Decompile.Param
