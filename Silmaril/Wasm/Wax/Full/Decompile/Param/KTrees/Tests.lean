module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs
import Silmaril.Wasm.Validation.Check.ValidateFinal
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs
meta import Silmaril.Wasm.Validation.Check.ValidateFinal

/-! # Executable regression tests: constant-tree modules with direct calls

These `#guard`s run in the interpreter. They are executable evidence only, not proofs. (The
kernel-checked witnesses are `decompile_selfCall` and `decompile_crossCall` in `KTrees.Thms`.)

* Production `Convert.decompile (ktreesMod fs)` is `ktreesAst fs`, and production `validate?`
  accepts the module, on a four-function list. That list has a call from `i64` to a later `i64`
  function, a nested call under a rotation, a call to a later function, and both signed minima.
* Argument order: the two operands of a call are not interchangeable in the expected AST.
* The call condition is not vacuous: a call from an `i32` function to an `i64` function fails
  `callsOk`, and production validation rejects that module. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def l32 (v : Int) : KTree .i32 := .lit (BitVec.ofInt 32 v)
def l64 (v : Int) : KTree .i64 := .lit (BitVec.ofInt 64 v)

def mixed : List (String × KFn) :=
  [("a", ⟨.i32, .bin .sub (.param 0) (.param 1)⟩),
   ("b", ⟨.i64, .call 3 (l64 (-3)) (.param 1)⟩),
   ("c", ⟨.i32, .call 0 (.bin .rotl (l32 5) (.param 1)) (.call 2 (.param 0) (l32 (-2147483648)))⟩),
   ("d", ⟨.i64, .bin .add (.param 0) (l64 (-9223372036854775808))⟩)]

def mismatched : List (String × KFn) :=
  [("a", ⟨.i32, .call 1 (.param 0) (.param 1)⟩), ("b", ⟨.i64, .param 0⟩)]

def decompilesOk (fs : List (String × KFn)) : Bool :=
  match Convert.decompile (ktreesMod fs) with
  | .ok a => a == ktreesAst fs
  | .error _ => false

def validates (fs : List (String × KFn)) : Bool :=
  (Silmaril.Wasm.Validation.validate? (ktreesMod fs)).isSome

#guard callsOk mixed
#guard decompilesOk mixed
#guard validates mixed
-- Argument order matters in the expected AST.
#guard !((KTree.call 0 (.param 1) (.param 0) : KTree .i32).wax ==
  (KTree.call 0 (.param 0) (.param 1) : KTree .i32).wax)
-- A width-mismatched call: rejected by `callsOk` and by production validation.
#guard !callsOk mismatched
#guard !validates mismatched

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesTests
