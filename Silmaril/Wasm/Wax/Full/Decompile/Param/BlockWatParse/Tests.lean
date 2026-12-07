module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockWatParse.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockWatParse.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable regression tests: the WAT reader on flat typed value blocks

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* The checked representative's tokens read back as its code.
* Wax's own `.plain` text for a value block reads back exactly. Production `compileWat` prints
  `x_0 + do i32 { x_1 * x_0 }` with a `block (result i32) … end`, and `CoreWat.textCore` reads
  that text back as the expected Core module. This is one sample, not a printer theorem.
* A body with an unbalanced `end`, or a block whose `end` is followed by an `$id`, does not read
  as the intended block.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BlockWatParseTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Formats.SExpEncoding

#guard (Source.expr? repCtx repToks).map (reprStr ·.val) == some (reprStr repCode)

/-- A Wax function whose body is a typed value block. -/
def blockSrc : String :=
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\n" ++
  "fn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    x_0 + do i32 { x_1 * x_0 };\n}\n"

/-- Its `.plain` WAT, as production `compileWat` prints it (pinned below). -/
def blockWat : String :=
  "(type $t_0 (func (param i32 i32) (result i32)))\n" ++
  "(func $f_0 (export \"run\") (type $t_0)\n  (param $x_0 i32) (param $x_1 i32) (result i32)\n" ++
  "  local.get $x_0\n  block (result i32)\n    local.get $x_1\n    local.get $x_0\n" ++
  "    i32.mul\n  end\n  i32.add\n)\n"

def blockCore : Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[.num (.int .i32), .num (.int .i32)], [.num (.int .i32)]⟩⟩]⟩]
    funcs := [⟨⟨0⟩, [], [.localGet ⟨0⟩,
      .block (.value (.num (.int .i32))) [.localGet ⟨1⟩, .localGet ⟨0⟩, .intBinOp .i32 .mul],
      .intBinOp .i32 .add]⟩]
    exports := [⟨"run", .func ⟨0⟩⟩] }

#guard (Wax.Full.Pipeline.compileWat {} .plain blockSrc.toUTF8).toOption == some blockWat

#guard (Wax.Full.CoreWat.textCore blockWat).map reprStr == some (reprStr blockCore)

-- An `$id` after an unnamed block's `end` is claimed as its end label: the read fails.
#guard (Source.expr? repCtx
  [.atom (.sym "block"), listOf [.atom (.sym "result"), .atom (.sym "i32")],
   .atom (.sym "local.get"), .atom (.id "x_0"), .atom (.sym "end"), .atom (.id "x_1")]).isNone

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BlockWatParseTests
