module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTree

@[expose] public section

/-! # Production decompile of every integer operator tree over two parameters

For every integer type `t` and every tree `e`, the production `Convert.decompile` of
`treeMod t (e.code t)` returns `treeAst t e`. There are no hypotheses: every tree is valid code
of type `[t, t] → [t]`, and the leaf indices are within the two parameters by construction
(`Fin 2`). The proof runs the production validator, the typed fold oracle and the conversion of
folded terms, each by induction over the tree (`Proofs.…ParamOpTree`). It enumerates no tree
shapes.

Not covered here: rendering and parse-back of the recovered text, functions with more
parameters, other value types, unary, comparison and conversion operators, lowering, and bytes.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Decompile equation for operator trees**: every tree is recovered as one nested Wax
expression. -/
theorem decompile_treeMod (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Convert.decompile (treeMod t (e.code t)) = .ok (treeAst t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeP.decompile_tree t e

/-- The binary operator profile is the tree `bin o (param 0) (param 1)`: the module. -/
theorem binOpMod_eq_treeMod (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    binOpMod t o = treeMod t ((OpTree.bin o (.param 0) (.param 1)).code t) := rfl

/-- The binary operator profile is the tree `bin o (param 0) (param 1)`: the AST. -/
theorem binOpAst_eq_treeAst (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    binOpAst t o = treeAst t (.bin o (.param 0) (.param 1)) := rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
