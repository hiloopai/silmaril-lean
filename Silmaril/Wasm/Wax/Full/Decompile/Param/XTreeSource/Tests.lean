module

import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Defs
import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

/-! # Executable regression tests: source prefix on the parameter-write subprofile

These `#guard`s run production `Convert.decompile`, `Render.render` and `parseString` in the
interpreter. They are executable evidence on samples, not proofs. The theorem is
`sourcePrefix_pw` in `XTreeSource.Thms`. They cover decompile, render and parse only: no
lowering, no Wasm reconstruction and no semantic claim.

* **Exact text:** the representative renders as
  `run(x_0: i32, x_1: i32) -> i32 { x_0 = x_0 + x_1; x_0; }`, line for line.
* **Parse back:** for the representative and for a sample with two writes (`sub`, `rotl`, `mul`)
  at `i64`, `RoundTrip.sourcePrefix` succeeds, and its result equals the decompiled AST after
  relocation. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSourceTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def renderOf (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    Option String :=
  match Convert.decompile (pwMod t ws e) with
  | .ok a => match Render.render a with
    | .ok s => some s
    | .error _ => none
  | .error _ => none

def parsesBack (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) : Bool :=
  match RoundTrip.sourcePrefix (pwMod t ws e) with
  | .ok p => relocModule Loc.dummy p == xtreesAstL [("run", pwFn t ws e)]
  | .error _ => false

def repW : List (Fin 2 × OpTree) := [(0, .bin .add (.param 0) (.param 1))]
def twoW : List (Fin 2 × OpTree) :=
  [(1, .bin .sub (.param 1) (.param 0)), (0, .bin .rotl (.param 0) (.param 1))]

#guard renderOf .i32 repW (.param 0) ==
  some "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\nfn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    x_0 = x_0 + x_1;\n    x_0;\n}\n"
#guard parsesBack .i32 repW (.param 0)
#guard parsesBack .i64 twoW (.bin .mul (.param 0) (.param 1))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSourceTests
