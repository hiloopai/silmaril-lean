module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Thms
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Wasm.Wax.Full.Lex.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBStmtText

/-! # Generated supported bodies: render, lex and parse

These theorems cover the two-parameter `run` module
(`fn f_0: t_0(x_0: T, x_1: T) -> T`, integer `T`) whose body is a non-empty list of generated
supported statements (`GStmt`, the generated sub-family of `BStmt`). There are no hypotheses.

* `render_gModule`: production `Render.render` prints the module as `gModText t s ss`.
* `lex_gModule`: production `lex` reads that text as exactly the token kinds
  `boundModKinds t (bodyKinds t ((s :: ss).map GStmt.toB))`. That is the `BStmt.kinds` interface
  of `BStmtParse`.
* `parseString_render_gstmts`: production `parseString` then reads the module back, up to
  locations. This composes `lex_gModule` with `BStmtParse.parseTokens_bstmts`.

**Exact token equality is not name resolution.** These theorems say the printed text lexes to
exactly the stated tokens and parses back to the same AST. They do not say any name is declared
or refers to anything: `let` and assignment targets, call arguments and callees are unchecked.

**Not covered:**
* `BStmt` statements whose names are not generated: the renderer prints names verbatim, so
  `return let;` does not lex as an identifier.
* The empty body `{}`, which needs a two-parameter `{}` header lexer.
* Compound assignment: the parser accepts it (`StmtListParse.statement_compound`), but
  production `Render` reports `unsupported "compound assignment"`.

Lowering and the Wasm round trip are not covered.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Render** the two-parameter module with a non-empty generated body. -/
theorem render_gModule (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) :
    Render.render (boundModuleAst t ((s :: ss).map fun s => (s.toB).wax t)) =
      .ok (gModText t s ss) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.render_gModule t s ss

/-- **Lex** it, to exactly the `BStmt.kinds` token interface. -/
theorem lex_gModule (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) :
    ∃ ts, lex (gModText t s ss).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = boundModKinds t (bodyKinds t ((s :: ss).map GStmt.toB)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.lex_gModule t s ss

/-- **Render, then production `parseString`**, up to locations. -/
theorem parseString_render_gstmts (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) :
    ∃ str p, Render.render (boundModuleAst t ((s :: ss).map fun s => (s.toB).wax t)) = .ok str ∧
      parseString str = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t ((s :: ss).map fun s => (s.toB).wax t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.parseString_render_gstmts t s ss

end Silmaril.Wasm.Wax.Full.Decompile.Param
