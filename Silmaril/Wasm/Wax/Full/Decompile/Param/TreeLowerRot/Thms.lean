module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTreeLowerRot

@[expose] public section

/-! # The operator-tree lowering premise, rotations included

`lowerTree_of` (`BoundLowerAt`) discharges `Task.lowerTree t e` for rotation-free trees only.
`lowerTree_of_depth` removes that restriction. `OpTree.toC` embeds the tree as a literal-free
constant tree with the same Wax expression and the same lowered code, so `ctreeAst t e.toC` is
`treeAst t e` and `ctreeLowered t e.toC` is `treeLowered t e`. `lowerCTree_of` (`CTreeLowerAt`)
then applies. The only premise is the elaboration depth of the embedding, which is the
production fuel bound.

**Boundary.** This is the lowering obligation only, and it is structural, not semantic. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The embedding keeps the Wax expression. -/
theorem OpTree.wax_toC (t : Silmaril.Wasm.IntType) (e : OpTree) :
    (e.toC : CTree t).wax = e.wax :=
  Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerRotP.wax_toC t e

/-- The embedding keeps the lowered code. -/
theorem OpTree.tcode_toC (t : Silmaril.Wasm.IntType) (e : OpTree) :
    (e.toC : CTree t).tcode = e.tcode t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerRotP.tcode_toC t e

/-- **The operator-tree lowering premise**, rotations included, within production fuel. -/
theorem lowerTree_of_depth (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hd : (e.toC : CTree t).toK.elabDepth ≤ 99998) : Task.lowerTree t e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerRotP.lowerTree_of_depth t e hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
