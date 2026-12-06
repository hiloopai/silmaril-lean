module

import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # Executable regression tests: rendering constant-tree modules

These `#guard`s run in the interpreter. They are not proofs. On a finite sample, production
decompile followed by render of `treeMod t c.code` is `ctreeText t c`. The sample is every tree
of depth at most 1 whose leaves are the parameters and the constants `0, -1, intMin, intMax`, over
`+`, `*` and `.rotl`, at `i32` and `i64`. One mixed module is pinned exactly. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeModuleRenderTests

meta section

open Silmaril.Wasm.Wax.Full

def leaves (t : Silmaril.Wasm.IntType) : List (CTree t) :=
  [.param 0, .param 1, .lit 0, .lit (BitVec.ofInt _ (-1)), .lit (BitVec.intMin _),
   .lit (BitVec.intMax _)]

def sample (t : Silmaril.Wasm.IntType) : List (CTree t) :=
  leaves t ++ ([.add, .mul, .rotl].flatMap fun (o : Silmaril.Wasm.IntBinOp) =>
    (leaves t).flatMap fun a => (leaves t).map fun b => .bin o a b)

def agrees (t : Silmaril.Wasm.IntType) (c : CTree t) : Bool :=
  match Convert.decompile (treeMod t c.code) with
  | .ok a => (Render.render a).toOption == some (String.ofList (ctreeText t c))
  | .error _ => false

#guard (sample .i32).length == 6 + 3 * 36
#guard (sample .i32).all (agrees .i32)
#guard (sample .i64).all (agrees .i64)
#guard String.ofList (ctreeText .i32 (.bin .rotl (.lit 5) (.param 1))) ==
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\nfn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    (5).rotl(x_1);\n}\n"

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeModuleRenderTests
