module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourceLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.StmtRun.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteSourceLex

/-! # Render and lex the shared `if` model's source (the I1 render/lex slice)

This is the render/lex half of I1 for the shared all-`i32` `if` model (`IteTopModel`). It stops
at the token-kind boundary `iStmtKinds` (`IteSourceLex.Defs`), which is where the production
parser proof (fa018288's lane) takes over.

* **Render** (`render_iModule`). Production `Render.render (iAst c a b)` is exactly
  `iModText c a b`: the module prefix, the statement `iStmtText c a b`, then `;\n}\n`.
* **Lex** (`lex_iModule`, from `stmtLex_i`). The production lexer reads `iModText c a b` as
  tokens whose kinds are `boundModKinds .i32 (iStmtKinds c a b ++ [.semi])`.

  The statement lexes as segments over the merged `BTree` lexer lemmas `seg_b` and `seg_stmt`:
  the head `if C => i32 {`, a branch (`A;` then `}`), ` else {`, and a branch again. It enters
  the shared two-parameter shell through `lex_boundStmtModule`.

Both hold for every tree triple, **rotations included**, with no premise. The merged `BTree`
render and lexer lemmas (`render_b`, `seg_b`, `seg_stmt`) are total since #9515. `iNoRot` stays a
constraint of the forthcoming parser and lowering proofs only.

Not here: the parser (`parseTokens` from these kinds to `boundModuleAst .i32 [iWax c a b]`), the
final `sourcePrefix_ite` composition, elaboration, lowering, `compileWat` and validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- **Render**: production `Render.render` prints the `if` model's AST as `iModText`. -/
theorem render_iModule (c a b : BTree) :
    Render.render (iAst c a b) = .ok (iModText c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteSourceLex.render_iModule c a b

/-- The statement's lexer facts. -/
theorem stmtLex_i (c a b : BTree) :
    StmtLex ⟨iStmtText c a b, iStmtKinds c a b⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteSourceLex.stmtLex_i c a b

/-- **Lex**: the production lexer reads the rendered module as the boundary kinds. -/
theorem lex_iModule (c a b : BTree) :
    ∃ ts, lex (iModText c a b).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = boundModKinds .i32 (iStmtKinds c a b ++ [.semi]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteSourceLex.lex_iModule c a b

end Silmaril.Wasm.Wax.Full.Decompile.Param
