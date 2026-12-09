module

import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall.Thms

/-! # `LCall` source modules: rendered text and production parse

`f_0` declares `x_2`, writes `x_2 = f_1(x_0, 7)`, then returns `x_2 + x_1`; `f_1` writes its own
parameter `x_0 = x_1 * -2` and returns `x_0`.
* `#guard`s (interpreter only): production `Render.render (lcAst two)` prints exactly the text
  below, and production `parseBytes` reads it back to `lcAst two` up to locations.
* A kernel-checked instance of `parseBytes_render_lcAst`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCallTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall

def f0 : LCFn :=
  ⟨.i32, 1, [(2, .call 1 (.local 0) (.lit 7))], .bin .add (.local 2) (.local 1), by decide⟩

def f1 : LCFn := ⟨.i32, 0, [(0, .bin .mul (.local 1) (.lit (-2)))], .local 0, by decide⟩

def two : List (String × LCFn) := [("a", f0), ("b", f1)]

def expected : String :=
  "type t_0 = fn(i32, i32) -> i32;\ntype t_1 = fn(i64, i64) -> i64;\n" ++
  "#[export = \"a\"]\nfn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    let x_2: i32;\n" ++
  "    x_2 = f_1(x_0, 7);\n    x_2 + x_1;\n}\n" ++
  "#[export = \"b\"]\nfn f_1: t_0(x_0: i32, x_1: i32) -> i32 {\n    x_0 = x_1 * -2;\n" ++
  "    x_0;\n}\n"

#guard Render.render (lcAst two) == .ok expected

#guard match parseBytes expected.toUTF8 with
  | .ok p => relocModule Loc.dummy p == lcAst two
  | .error _ => false

example : ∃ s p, Render.render (lcAst two) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
    relocModule Loc.dummy p = lcAst two :=
  parseBytes_render_lcAst two

example : ∃ s p, Render.render (lcAst two) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
    SameUpToLoc p (lcAst two) :=
  parseBytes_render_lcAst_same two

end Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCallTests
