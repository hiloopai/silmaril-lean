module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # The open lowering obligation for the operator-tree family

`Task.lowerTree t e` is the lowering premise of the operator-tree pipeline. Every module equal to
`treeAst t e` up to locations lowers, by production `Lower.lowerModule`, to `treeLowered t e`.

* It is success-only: it says nothing about failures or their messages.
* It is not proved here. `OpTreeResolve.Tests` checks it on complete enumerations for `treeAst`
  itself. A proof needs production `Lower` to be total on this path, which belongs to the lowering
  lane.

The other open premise of the pipeline is `Task.renderLexTree` (`OpTreeModuleParse.Defs`), owned
by the lexer lane. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Open obligation (lowering lane).** Every module equal to `treeAst t e` up to locations lowers
to `treeLowered t e`. -/
def Task.lowerTree (t : Silmaril.Wasm.IntType) (e : OpTree) : Prop :=
  ∀ p, SameUpToLoc p (treeAst t e) → Lower.lowerModule p = .ok (treeLowered t e)

end Silmaril.Wasm.Wax.Full.Decompile.Param
