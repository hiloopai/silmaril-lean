module

public import Silmaril.Wasm.Wax.Full.LexInt.OpTree.Defs

@[expose] public section

/-! # The rendered text of the operator-tree module

`treeText t e` is the source the production renderer prints for `Decompile.Param.treeAst t e`:
```
type t_0 = fn(T, T) -> T;
#[export = "run"]
fn f_0: t_0(x_0: T, x_1: T) -> T {
    <opText 0 e>;
}
```
`T` is `i32` or `i64`. `modPrefix t` is everything before the body, including the body's four
spaces of indentation. `LexInt.OpTreeModule.Thms` proves that the renderer prints this text and
that the production lexer reads it as `Decompile.Param.treeKinds t e`.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

/-- The text before the body of the operator-tree module. -/
def modPrefix : Silmaril.Wasm.IntType → String
  | .i32 => "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\n" ++
      "fn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    "
  | .i64 => "type t_0 = fn(i64, i64) -> i64;\n#[export = \"run\"]\n" ++
      "fn f_0: t_0(x_0: i64, x_1: i64) -> i64 {\n    "

/-- The rendered operator-tree module. -/
def treeText (t : Silmaril.Wasm.IntType) (e : Decompile.Param.OpTree) : List Char :=
  (modPrefix t).toList ++ opText 0 e ++ ";\n}\n".toList

end Silmaril.Wasm.Wax.Full.LexInt
