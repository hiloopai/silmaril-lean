module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Thms

/-! # Decompile → render → parse for operator-tree modules, unconditionally

`OpTreeModuleParse.Thms` composes the proved decompiler and parser stages with the render/lex
obligation `Task.renderLexTree t e` as a hypothesis. `LexInt.renderLexTree` proves that
obligation for every `t` and `e`, so these restatements drop it. They have no hypotheses.
Lowering and bytes are not covered.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Render, then parse**, for every operator-tree module. -/
theorem parseString_render_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ s p, Render.render (treeAst t e) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = treeAst t e :=
  parseString_render_treeAst_of (LexInt.renderLexTree t e)

/-- **The production source prefix** (decompile, render, parse) of every operator-tree
module. -/
theorem sourcePrefix_treeMod (t : Silmaril.Wasm.IntType) (e : OpTree) :
    (RoundTrip.sourcePrefix (treeMod t (e.code t))).map (relocModule Loc.dummy) =
      .ok (treeAst t e) :=
  sourcePrefix_treeMod_of t e (LexInt.renderLexTree t e)

end Silmaril.Wasm.Wax.Full.Decompile.Param
