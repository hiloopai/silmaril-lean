module

public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs

@[expose] public section

/-! # The two-parameter `run` module with an empty body

With no statements the renderer prints the braces as `{}`:
```
type t_0 = fn(T, T) -> T;
#[export = "run"]
fn f_0: t_0(x_0: T, x_1: T) -> T {}
```
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

/-- The two-parameter `run` module with an empty body, as the renderer prints it. -/
def boundEmptyText : Silmaril.Wasm.IntType → String
  | .i32 => "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\n" ++
      "fn f_0: t_0(x_0: i32, x_1: i32) -> i32 {}\n"
  | .i64 => "type t_0 = fn(i64, i64) -> i64;\n#[export = \"run\"]\n" ++
      "fn f_0: t_0(x_0: i64, x_1: i64) -> i64 {}\n"

end Silmaril.Wasm.Wax.Full.LexInt
