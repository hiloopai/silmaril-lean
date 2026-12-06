module

public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule

/-! # Render → lex for the whole operator-tree module

For every integer type `t` and every operator tree `e`:

* `render_treeAst`: the production renderer prints `Decompile.Param.treeAst t e` as `treeText t e`;
* `lex_treeText`: production `lex` of that text succeeds, with token kinds
  `Decompile.Param.treeKinds t e`;
* `renderLexTree`: together, `Decompile.Param.Task.renderLexTree t e`, with no hypotheses.

The lexer proof composes run segments (`LexInt.RunSeg`): the fixed module prefix, the body by
`LexInt.seg_opTree` (followed by `;`), the `;` `}` tail and `eof`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Render** the operator-tree module. -/
theorem render_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Render.render (treeAst t e) = .ok (String.ofList (treeText t e)) :=
  Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.render_treeAst t e

/-- **Lex** the rendered module. -/
theorem lex_treeText (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ ts, lex (String.ofList (treeText t e)).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = treeKinds t e :=
  Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.lex_treeText t e

/-- **The render/lex obligation of the operator-tree module**, for every `t` and `e`. -/
theorem renderLexTree (t : Silmaril.Wasm.IntType) (e : OpTree) : Task.renderLexTree t e :=
  Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.renderLexTree t e

end Silmaril.Wasm.Wax.Full.LexInt
