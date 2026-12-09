module

meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxRender.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxRenderTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

meta section

private def nested : STree :=
  .bin .rotl (.ite (.local 0) (.blk (.local 1)) (.local 0)) (.local 1)

-- The receiver is a bare `if`; only the enclosing statement receives outer parentheses.
private def expected : String :=
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\n" ++
  "fn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n" ++
  "    (if x_0 => i32 {\n        do i32 {\n            x_1;\n        };\n" ++
  "    } else {\n        x_0;\n    }.rotl(x_1));\n}\n"

#guard stModuleText nested == expected
#guard (Render.render (boundModuleAst .i32 [nested.wax])).toOption == some expected

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxRenderTests
