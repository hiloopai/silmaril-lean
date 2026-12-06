module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLetRetModuleParse

/-! # Render, lex and parse the two-parameter `let` / operator-tree / `return` module

For an integer type `T` and every operator tree `e`, take the module `boundModuleAst T
(letRetWax T e)`:
```
type t_0 = fn(T, T) -> T;
#[export = "run"]
fn f_0: t_0(x_0: T, x_1: T) -> T {
    let x_2: T = e;
    return x_2;
}
```

`parseString_render_letRet`: production `Render.render` prints this module, and production
`parseString` reads the text back to the same module, up to locations. There are no hypotheses.
The pieces are:

* the render of the statements;
* the statement-run lexer (`StmtRun.lex_boundStmtModule`), with `stmtLex_let` and `stmtLex_ret`;
* `BoundBodyParse.parseTokens_letRet`, fa018288's parser for `letRetKinds`.

Scope: render, lex and parse of this source family, up to locations. The header declares `x_0`
and `x_1` and the `let` declares `x_2`. No name resolution, typing, lowering or elaboration is
claimed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Render, lex and parse** the two-parameter `let` / `return` module, for every tree. -/
theorem parseString_render_letRet (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ s p, Render.render (boundModuleAst t (letRetWax t e)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t (letRetWax t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LetRetModuleParse.parseString_render_letRet t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
