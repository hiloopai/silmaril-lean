module

import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # Executable regression tests: rendered text of numeric constant modules

These `#guard`s run in the interpreter. They pin the rendered text of the production decompile →
render pipeline at representative bit patterns, so that the symbolic statements of `Num.Thms` can be
read against concrete strings. They are not proofs. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumTests

meta section

open Silmaril.Wasm.Wax.Full

def text (m : Silmaril.Wasm.Module) : String :=
  match Convert.decompile m with
  | .ok a => (Render.render a).toOption.getD "render error"
  | .error _ => "decompile error"

def body (m : Silmaril.Wasm.Module) : String :=
  (((text m).splitOn "{\n    ").getD 1 "").takeWhile (· != ';') |>.toString

#guard body (constI64 (BitVec.ofInt 64 (-9223372036854775808))) == "(-9223372036854775808 : i64)"
#guard body (constI64 42#64) == "(42 : i64)"
#guard body (constF32 0x3FC00000#32) == "(0x1.800000p+0 : f32)"
#guard body (constF32 0x80000000#32) == "(-0x0p+0 : f32)"
#guard body (constF32 0x7FC00001#32) == "(nan:0x400001 : f32)"
#guard body (constF64 0xFFF0000000000000#64) == "-inf"
#guard body (constF64 0x0000000000000001#64) == "0x0.0000000000001p-1022"
#guard text (constF64 0x3FF0000000000000#64) ==
  "type t_0 = fn() -> f64;\n#[export = \"run\"]\nfn f_0: t_0() -> f64 {\n    0x1.0000000000000p+0;\n}\n"

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumTests
