module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTree

@[expose] public section

/-! # Production decompile of every operator tree with constant leaves

For every integer type `t` and every `c : CTree t` (parameters, constants of any bit pattern, and
all fifteen integer binary operators), the production `Convert.decompile` of `treeMod t c.code`
returns `ctreeAst t c`. There are no hypotheses.

* `intLit_eq_litWax`: the production literal printer agrees with the explicit `litWax`. That is
  signed decimal digits, with a unary minus exactly when `b.toInt < 0`, and the `i64` ascription
  at `i64`. So the specification states the constant shape itself rather than deferring to
  production.
* `OpTree.toC` embeds the constant-free trees with the same code (`code_toC`) and the same AST
  (`ast_toC`). `decompile_treeMod` is the special case `decompile_ctreeMod_toC`.

Rendering is proved for every tree:

* the expression: `render_ctree` (module `CTreeText.Thms`), which builds on the constant-leaf
  equation (`LexInt.render_litWax`, #8673) and the constant-receiver equations (`CTreeRender`);
* the surrounding module: `render_ctreeAst` and `decompile_render_ctreeMod` (module
  `CTreeModuleRender.Thms`).

Production render followed by production `lex` is proved by the lexer lane (#8693):
`LexInt.renderLex_ctree` (module `LexInt.CTreeModule.Thms`) gives the token kinds
`LexInt.ctreeModKinds t c` for every tree. Resolve and project of the lowered module are proved in
`CTreeResolve.Thms` (`resolveToCore_ctreeLowered`).

Not covered: parse-back of those tokens, lowering (the tracked obligation `Task.lowerCTree`), and
bytes. `CTreePipeline.Thms` composes the stages into the production pipeline with parse-back and
lowering as two explicit open premises.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The production literal printer agrees with the explicit constant shape. -/
theorem intLit_eq_litWax (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Convert.intLit t b = litWax t b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeP.intLit_eq_litWax t b

/-- **Decompile equation for operator trees with constants.** -/
theorem decompile_ctreeMod (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Convert.decompile (treeMod t c.code) = .ok (ctreeAst t c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeP.decompile_ctree t c

/-- The embedding keeps the stack code. -/
theorem code_toC {t : Silmaril.Wasm.IntType} (e : OpTree) : (e.toC : CTree t).code = e.code t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeP.code_toC e

/-- The embedding keeps the expected AST. -/
theorem ast_toC (t : Silmaril.Wasm.IntType) (e : OpTree) : ctreeAst t e.toC = treeAst t e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeP.ast_toC t e

/-- The constant-free case is the operator-tree theorem. -/
theorem decompile_ctreeMod_toC (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Convert.decompile (treeMod t (e.code t)) = .ok (treeAst t e) := by
  rw [← code_toC, ← ast_toC]; exact decompile_ctreeMod t e.toC

end Silmaril.Wasm.Wax.Full.Decompile.Param
