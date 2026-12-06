module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Defs

@[expose] public section

/-! # Constant-tree lowering composition

The constant-free embedding is the smallest compositional consequence of the production
lowering premises. It transports `Task.lowerTree` across `OpTree.toC`, using the independently
proved AST and lowered-module equations. It makes no claim for constant leaves.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The constant-free `CTree` embedding inherits the production lowering premise. -/
theorem lowerCTree_toC (t : Silmaril.Wasm.IntType) (e : OpTree)
    (h : Task.lowerTree t e) : Task.lowerCTree t e.toC := by
  intro p hp
  rw [ctreeLowered_toC]
  apply h p
  simpa [ast_toC] using hp

end Silmaril.Wasm.Wax.Full.Decompile.Param
