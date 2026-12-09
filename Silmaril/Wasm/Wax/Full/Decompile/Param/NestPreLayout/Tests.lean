module

import Silmaril.Wasm.Wax.Full.Decompile.Param.NestPreLayout.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.NestPreLayout.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable regression tests: the module layout around a nested body

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* `BodyFixed.preorder` fails on the representative: its pre-order lists the block's body too.
* The representative's module, laid out by the native printer, is exactly the text production
  `compileWat .plain` prints for `x_0 + do i32 { x_1 * x_0 }`. This is a sample agreement, not
  a lowering claim.
* A triply nested `i64` body's module lays out as the header, its body text and `)`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NestPreLayoutTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

#guard (Target.preorderList nestRepBody).length == nestRepBody.length + 3

/-- The source whose function body is the representative. -/
def repSrc : String :=
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\n" ++
  "fn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    x_0 + do i32 { x_1 * x_0 };\n}\n"

#guard (Pipeline.compileWat {} .plain repSrc.toUTF8).toOption.isSome

#guard (Wat.renderModule .plain (oneFuncLowered .i32 nestRepBody)).toOption ==
  (Pipeline.compileWat {} .plain repSrc.toUTF8).toOption

/-- Three nested `i64` value blocks around `local.get $x_1`. -/
def deepBody : List Target.TInstr :=
  [valBlock .i64 [valBlock .i64 [valBlock .i64 ((OpTree.param 1).tcode .i64)]]]

#guard (Wat.renderInstrs deepBody 1).toOption.isSome

#guard (Wat.renderModule .plain (oneFuncLowered .i64 deepBody)).toOption ==
  (Wat.renderInstrs deepBody 1).toOption.map (oneFuncText .i64)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.NestPreLayoutTests
