module

import Silmaril.Wasm.Wax.Full.Decompile.Param.CTrees.Defs
import Silmaril.Wasm.Validation.Check.ValidateFinal
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CTrees.Defs
meta import Silmaril.Wasm.Validation.Check.ValidateFinal

/-! # Executable regression tests: decompiling mixed-width constant-tree modules

These `#guard`s run in the interpreter. They are executable evidence on a small sample, not
proofs. They check that production `Convert.decompile (ctreesMod fs)` is `ctreesAst fs` and that
production `validate?` accepts the module. The sample lists are:

* the empty list;
* one function of each width;
* four functions mixing widths, with parameters and constants (including both signed minima), a
  constant rotation receiver, and an `i32` function after an `i64` one, so the type index and
  the per-function parameters are exercised.

Two guards check that the comparison is not vacuous: swapping export names, or changing one
function's width, gives a different AST. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreesTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def l32 (v : Int) : CTree .i32 := .lit (BitVec.ofInt 32 v)
def l64 (v : Int) : CTree .i64 := .lit (BitVec.ofInt 64 v)

def mixed : List (String × CFn) :=
  [("a", ⟨.i32, .bin .add (.param 0) (l32 (-5))⟩),
   ("b", ⟨.i64, .bin .rotl (l64 (-3)) (.param 1)⟩),
   ("c", ⟨.i32, .bin .sub (l32 (-2147483648)) (.param 1)⟩),
   ("d", ⟨.i64, .bin .mul (.param 0) (l64 (-9223372036854775808))⟩)]

def samples : List (List (String × CFn)) :=
  [[], [("run", ⟨.i32, .param 0⟩)], [("run", ⟨.i64, l64 3⟩)], mixed]

def decompilesOk (fs : List (String × CFn)) : Bool :=
  match Convert.decompile (ctreesMod fs) with
  | .ok a => a == ctreesAst fs
  | .error _ => false

def validates (fs : List (String × CFn)) : Bool :=
  (Silmaril.Wasm.Validation.validate? (ctreesMod fs)).isSome

#guard samples.length == 4
#guard samples.all decompilesOk
#guard samples.all validates
-- Non-vacuity: a different export order or width gives a different AST.
#guard !(ctreesAst mixed == ctreesAst ((mixed.map Prod.snd).zip ["b", "a", "c", "d"] |>.map
  fun (f, n) => (n, f)))
#guard !(ctreesAst [("run", ⟨.i32, .param 0⟩)] == ctreesAst [("run", ⟨.i64, .param 0⟩)])

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreesTests
