module

import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # Executable regression tests: decompiling operator trees with constants

These `#guard`s run in the interpreter. They are not proofs. On a finite, cheap sample they check
two things:

* production `Convert.decompile (treeMod t c.code)` is `ctreeAst t c`;
* production `Convert.intLit` agrees with `litWax` on signed minima, maxima, `0`, `±1` and `-2`.

The sample is every tree of depth at most 1 over `+`, `-`, `>>s` and `.rotl` whose leaves are the
two parameters and those constants, at `i32` and `i64`. It also pins the rendered text of two
mixed trees: a negative operand, and the `i64` ascription. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeTests

meta section

open Silmaril.Wasm.Wax.Full

def consts (t : Silmaril.Wasm.IntType) : List (BitVec t.width) :=
  [0, 1, BitVec.ofInt _ (-1), BitVec.ofInt _ (-2), BitVec.intMin _, BitVec.intMax _]

def leaves (t : Silmaril.Wasm.IntType) : List (CTree t) :=
  [.param 0, .param 1] ++ (consts t).map .lit

def ops : List Silmaril.Wasm.IntBinOp := [.add, .sub, .shr .signed, .rotl]

def sample (t : Silmaril.Wasm.IntType) : List (CTree t) :=
  leaves t ++ (ops.flatMap fun o => (leaves t).flatMap fun a => (leaves t).map fun b => .bin o a b)

def decompileOk (t : Silmaril.Wasm.IntType) (c : CTree t) : Bool :=
  match Convert.decompile (treeMod t c.code) with
  | .ok a => a == ctreeAst t c
  | .error _ => false

#guard (sample .i32).length == 8 + 4 * 64
#guard (sample .i32).all (decompileOk .i32)
#guard (sample .i64).all (decompileOk .i64)
#guard (consts .i32).all fun b => Convert.intLit .i32 b == litWax .i32 b
#guard (consts .i64).all fun b => Convert.intLit .i64 b == litWax .i64 b

def text (t : Silmaril.Wasm.IntType) (c : CTree t) : String :=
  match Convert.decompile (treeMod t c.code) with
  | .ok a => (Render.render a).toOption.getD "render error"
  | .error _ => "decompile error"

#guard text .i32 (.bin .add (.param 0) (.lit (BitVec.intMin 32))) ==
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\nfn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    x_0 + -2147483648;\n}\n"
#guard text .i64 (.bin .shl (.lit 3) (.param 1)) ==
  "type t_0 = fn(i64, i64) -> i64;\n#[export = \"run\"]\nfn f_0: t_0(x_0: i64, x_1: i64) -> i64 {\n    (3 : i64) << x_1;\n}\n"

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeTests
