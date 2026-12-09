module

import Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatParse.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatParse.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable regression tests: the WAT reader on a flat result-valued `if`

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* Production `compileWat .plain` prints `if x_0 => i32 { do i32 { x_1 } } else { x_0 }` with
  `iteRepToks`'s shape, and `CoreWat.textCore` reads it back as the module with body
  `iteRepCode`. This is one sample, not a printer theorem.
* The suffix conditions are needed: an `$id` after `end`, or at the start of the else-branch, is
  claimed as a label and the read fails.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatParseTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Formats.SExpEncoding

def iteSrc : String :=
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\n" ++
  "fn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n" ++
  "    if x_0 => i32 { do i32 { x_1 } } else { x_0 };\n}\n"

def iteWat : String :=
  "(type $t_0 (func (param i32 i32) (result i32)))\n" ++
  "(func $f_0 (export \"run\") (type $t_0)\n  (param $x_0 i32) (param $x_1 i32) (result i32)\n" ++
  "  local.get $x_0\n  if (result i32)\n    block (result i32)\n      local.get $x_1\n" ++
  "    end\n  else\n    local.get $x_0\n  end\n)\n"

#guard (Pipeline.compileWat {} .plain iteSrc.toUTF8).toOption == some iteWat

#guard (CoreWat.textCore iteWat).map (fun m => reprStr (m.funcs.map (·.body))) ==
  some (reprStr [iteRepCode])

#guard (Source.expr? iteRepCtx (iteNoElseRepToks ++ [.atom (.id "x_1")])).isNone

#guard (Source.expr? iteRepCtx
  [.atom (.sym "local.get"), .atom (.id "x_0"),
   .atom (.sym "if"), listOf [.atom (.sym "result"), .atom (.sym "i32")],
   .atom (.sym "local.get"), .atom (.id "x_1"),
   .atom (.sym "else"), .atom (.id "x_0"), .atom (.sym "local.get"), .atom (.id "x_0"),
   .atom (.sym "end")]).isNone

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatParseTests
