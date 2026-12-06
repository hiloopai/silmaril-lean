module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BinOp.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BinOp.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # Executable regression tests: rendering the binary operator profile

These `#guard`s run in the interpreter. They are not proofs. They pin the rendered text for an
infix operator, a signed/unsigned shift and a rotation (method call). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BinOpTests

meta section

open Silmaril.Wasm.Wax.Full

def text (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) : String :=
  match Convert.decompile (binOpMod t o) with
  | .ok a => (Render.render a).toOption.getD "render error"
  | .error _ => "decompile error"

#guard text .i32 .add ==
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\nfn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    x_0 + x_1;\n}\n"
#guard text .i32 (.shr .unsigned) ==
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\nfn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    x_0 >>u x_1;\n}\n"
#guard text .i64 .rotl ==
  "type t_0 = fn(i64, i64) -> i64;\n#[export = \"run\"]\nfn f_0: t_0(x_0: i64, x_1: i64) -> i64 {\n    x_0.rotl(x_1);\n}\n"

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BinOpTests
