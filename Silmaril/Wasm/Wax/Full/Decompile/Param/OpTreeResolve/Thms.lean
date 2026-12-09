module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeResolve

@[expose] public section

/-! # Production resolve-and-project of every lowered operator-tree module

For every integer type `t` and every operator tree `e`, production `resolveToCore` (the
production `Resolve.module_`, then `Bridge.toCoreModule`) of `treeLowered t e` returns exactly
`treeMod t (e.code t)`. That is the original Wasm module whose body is the tree's post-order
stack code. There are no hypotheses.

This generalizes `resolveToCore_constLowered` from a single constant to an arbitrary body. The
proof inducts over the tree for each production traversal of the body, and closes the
module-level steps by kernel evaluation.

Not covered here: that production lowering of `treeAst t e` (the decompiled AST) produces
`treeLowered t e`. `OpTreeResolve.Tests` checks it on samples. A proof is blocked on totality of
production `Lower` (`partial` definitions on its path, such as `flattenGuarded`), which belongs
to the lowering lane.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Resolve and project the lowered tree module**: production `resolveToCore` returns the
original Wasm module. -/
theorem resolveToCore_treeLowered (t : Silmaril.Wasm.IntType) (e : OpTree) :
    resolveToCore (treeLowered t e) = .ok (treeMod t (e.code t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.resolveToCore_tree t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
