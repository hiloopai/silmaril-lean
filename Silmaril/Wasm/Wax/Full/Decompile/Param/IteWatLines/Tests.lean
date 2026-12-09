module

import Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatLines.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatLines.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable regression tests: a result-valued `if` in Wax's native WAT printer

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* The body `local.get $x_0` followed by the representative `if` renders as the body text that
  production `compileWat .plain` prints for `if x_0 => i32 { do i32 { x_1 } } else { x_0 }`.
* The representative's rendering lexes as #9492's `iteRepToks` after `local.get $x_0`.
* With an empty else-branch, the printer emits no `else` line.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatLinesTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render

def iteBody : String :=
  "  local.get $x_0\n  if (result i32)\n    block (result i32)\n      local.get $x_1\n" ++
  "    end\n  else\n    local.get $x_0\n  end\n"

#guard (Wat.renderInstrs ((OpTree.param 0).tcode .i32 ++ [iteRepIf]) 1).toOption == some iteBody

def iteSrc : String :=
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\n" ++
  "fn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n" ++
  "    if x_0 => i32 { do i32 { x_1 } } else { x_0 };\n}\n"

#guard ((Pipeline.compileWat {} .plain iteSrc.toUTF8).toOption.map
  fun w => (w.splitOn iteBody).length) == some 2

#guard ((Wat.renderInstrs [iteRepIf] 1).toOption.bind fun s =>
    lexGo .core3 (s.length + 1) s.toList).map reprStr ==
  some (reprStr (elemToks (iteRepToks.drop 2)))

#guard (Wat.renderInstrs [valIf .i64 ((OpTree.param 1).tcode .i64) []] 1).toOption ==
  some "  if (result i64)\n    local.get $x_1\n  end\n"

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatLinesTests
