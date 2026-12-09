module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # Executable regression tests: decompiling and rendering operator trees

These `#guard`s run in the interpreter. They are not proofs. They pin the rendered text of
nested trees, which shows how the renderer places parentheses around recovered subexpressions,
including a rotation (method call) inside an infix operator. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeTests

meta section

open Silmaril.Wasm.Wax.Full

def text (t : Silmaril.Wasm.IntType) (e : OpTree) : String :=
  match Convert.decompile (treeMod t (e.code t)) with
  | .ok a => (Render.render a).toOption.getD "render error"
  | .error _ => "decompile error"

def header (ty : String) : String :=
  s!"type t_0 = fn({ty}, {ty}) -> {ty};\n#[export = \"run\"]\nfn f_0: t_0(x_0: {ty}, x_1: {ty}) -> {ty} \{\n    "

-- (x_0 - x_1) * x_0
#guard text .i32 (.bin .mul (.bin .sub (.param 0) (.param 1)) (.param 0)) ==
  header "i32" ++ "(x_0 - x_1) * x_0;\n}\n"
-- x_0 - (x_1 - x_0): right nesting keeps its parentheses
#guard text .i32 (.bin .sub (.param 0) (.bin .sub (.param 1) (.param 0))) ==
  header "i32" ++ "x_0 - (x_1 - x_0);\n}\n"
-- (x_0 + x_1).rotl(x_1 >>s x_0)
#guard text .i64 (.bin .rotl (.bin .add (.param 0) (.param 1)) (.bin (.shr .signed) (.param 1) (.param 0))) ==
  header "i64" ++ "(x_0 + x_1).rotl(x_1 >>s x_0);\n}\n"

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeTests
