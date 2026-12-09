module

public import Silmaril.Wasm.Wax.Full.LexInt.CTreeModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.Thms
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTreeModule

/-! # Lex the rendered constant-tree module

For every integer type `t` and every tree `c : CTree t`:

* `lex_ctreeText`: production `lex` of the module text `ctreeText t c` (#8691) succeeds, with
  token kinds `ctreeModKinds t c`. These are the fixed module tokens around
  `ctreeKinds Render.pStmt c`;
* `renderLex_ctree`: composed with #8691's `render_ctreeAst`, production render of `ctreeAst t c`
  succeeds, and production `lex` of the result has those kinds;
* `ctreeModKinds_toC`: on the constant-free trees the model is `treeKinds` (#8649).

The run reuses the operator-tree module's prefix segment. Its boundary only needs the body's first
scalar to be neither a space nor a tab. It then uses `seg_ctree` for the body before `;`, the
`;` `}` tail, and `eof`. This is lexing only. It makes no parser claim, no read-back claim, and
no lowering or bytes claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Lex** the constant-tree module text. -/
theorem lex_ctreeText (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ∃ ts, lex (String.ofList (ctreeText t c)).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = ctreeModKinds t c :=
  Proofs.Wasm.Wax.Full.LexInt.CTreeModule.lex_ctreeText t c

/-- **Render, then lex** the constant-tree module. -/
theorem renderLex_ctree (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ∃ s ts, Render.render (ctreeAst t c) = .ok s ∧ lex s.toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = ctreeModKinds t c := by
  obtain ⟨ts, h1, h2⟩ := lex_ctreeText t c
  exact ⟨_, ts, render_ctreeAst t c, h1, h2⟩

/-- On constant-free trees the module token model is `treeKinds`. -/
theorem ctreeModKinds_toC (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ctreeModKinds t e.toC = treeKinds t e :=
  Proofs.Wasm.Wax.Full.LexInt.CTreeModule.ctreeModKinds_toC t e

end Silmaril.Wasm.Wax.Full.LexInt
