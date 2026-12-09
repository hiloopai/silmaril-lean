module

import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLines.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLines.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable regression tests: nested typed value blocks in Wax's native WAT printer

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* The representative's lines are the literal text below. That text is the function body
  production `compileWat .plain` prints for `x_0 + do i32 { x_1 * x_0 }`.
* The representative's tokens read back through production `Source.expr?` as the expected code.
* A deeper nesting renders with each block's body one level further in.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLinesTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The representative's body text. -/
def repText : String :=
  "  local.get $x_0\n  block (result i32)\n    local.get $x_1\n    local.get $x_0\n" ++
  "    i32.mul\n  end\n  i32.add\n"

#guard (Wat.renderInstrs nestRepBody 1).toOption == some repText

#guard (Wat.renderInstrs nestRepBody 1).toOption ==
  some (String.join (nestRepLines.map fun l => l.render ++ "\n"))

/-- The source whose `.plain` function body is `repText`. -/
def repSrc : String :=
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\n" ++
  "fn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    x_0 + do i32 { x_1 * x_0 };\n}\n"

#guard ((Pipeline.compileWat {} .plain repSrc.toUTF8).toOption.map
  fun w => (w.splitOn repText).length) == some 2

#guard (Source.expr? { locals := [some "x_0", some "x_1"] } nestRepToks).map
    (reprStr ·.val) ==
  some (reprStr [Instr.localGet ⟨0⟩,
    .block (.value (.num (.int .i32))) [.localGet ⟨1⟩, .localGet ⟨0⟩, .intBinOp .i32 .mul],
    .intBinOp .i32 .add])

/-- A value block inside a value block inside the representative's block. -/
def deepBody : List Target.TInstr :=
  [valBlock .i64 [valBlock .i64 [valBlock .i64 ((OpTree.param 1).tcode .i64)]]]

#guard (Wat.renderInstrs deepBody 1).toOption == some
  ("  block (result i64)\n    block (result i64)\n      block (result i64)\n" ++
   "        local.get $x_1\n      end\n    end\n  end\n")

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLinesTests
