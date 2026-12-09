module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeText.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs

@[expose] public section

/-! # The rendered constant-tree module

`ctreeText t c` is the source the production renderer prints for `ctreeAst t c`:
```
type t_0 = fn(T, T) -> T;
#[export = "run"]
fn f_0: t_0(x_0: T, x_1: T) -> T {
    <CTree.text Render.pStmt c>;
}
```
`T` is `i32` or `i64`. The text before the body is the lexer lane's `LexInt.modPrefix t`, read-only,
and the body is the expression text model `CTree.text` at statement level. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- The rendered constant-tree module. -/
def ctreeText (t : Silmaril.Wasm.IntType) (c : CTree t) : List Char :=
  (modPrefix t).toList ++ c.text Render.pStmt ++ ";\n}\n".toList

end Silmaril.Wasm.Wax.Full.Decompile.Param
