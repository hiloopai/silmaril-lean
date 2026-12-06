module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBStmtModuleParse

/-! # Render, lex and parse the two-parameter module with a generated statement body

For an integer type `T` and any non-empty list of generated statements `s :: ss` (`GStmt`: flat
calls, `let x_k: T = e`, `x_k = e`, `return e`, `return x_k`, expression statements), take the
module `boundModuleAst T` whose body is the parser lane's statements `(GStmt.toB s).wax T`, for
`s` in the list.

`parseString_render_gstmts`: production `Render.render` prints this module, and production
`parseString` reads the text back to the same module, up to locations. There are no hypotheses.
The pieces are:

* `bodyKinds_toB`: #8818's `bodyKinds` is the statement-run kinds of the statements' `lex`
  forms;
* each statement's render (`render_stmt`), joined through #8810's `render_boundModule`;
* the statement-run lexer (`StmtRun.lex_boundStmtModule`) with `stmtLex_gen`;
* #8818's `BStmtParse.parseTokens_bstmts`.

Scope: render, lex and parse of this source family, up to locations, for non-empty bodies. The
header declares `x_0` and `x_1`. No name resolution, typing, lowering or elaboration is claimed:
locals and callees are unchecked generated names.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- #8818's body token shape of generated statements is the statement-run kinds, then `;`. -/
theorem bodyKinds_toB (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) :
    bodyKinds t ((s :: ss).map GStmt.toB) =
      stmtsKinds (s.lex t) (ss.map (GStmt.lex t)) ++ [.semi] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BStmtModuleParse.bodyKinds_toB t s ss

/-- **Render, lex and parse** the two-parameter module with a non-empty generated body. -/
theorem parseString_render_gstmts (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) :
    ∃ str p, Render.render (boundModuleAst t ((s :: ss).map fun s => (GStmt.toB s).wax t)) =
        .ok str ∧ parseString str = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t ((s :: ss).map fun s => (GStmt.toB s).wax t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BStmtModuleParse.parseString_render_gstmts t s ss

end Silmaril.Wasm.Wax.Full.Decompile.Param
