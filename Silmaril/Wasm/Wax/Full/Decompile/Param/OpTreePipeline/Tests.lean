module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Defs
import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

/-! # Executable regression tests: the whole production pipeline on operator-tree modules

These `#guard`s run in the interpreter. They are not proofs. They run production
`RoundTrip.pipeline` (decompile, render, parse, lower, resolve, project) on `treeMod t (e.code t)`.
Each run must return a module whose printed form is that of the input. The samples are all 62 trees
of depth at most 1 over all fifteen operators, at `i32` and `i64`, and all 590 trees of depth at
most 2 over `-`, `*` and `.rotl`, at `i32`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipelineTests

meta section

open Silmaril.Wasm.Wax.Full

def ops : List Silmaril.Wasm.IntBinOp :=
  [.add, .sub, .mul, .div .signed, .div .unsigned, .rem .signed, .rem .unsigned, .and, .or, .xor,
   .shl, .shr .signed, .shr .unsigned, .rotl, .rotr]

/-- Every tree of depth at most `d` over the operators `os`. -/
def allTrees (os : List Silmaril.Wasm.IntBinOp) : Nat → List OpTree
  | 0 => [.param 0, .param 1]
  | d + 1 => [.param 0, .param 1] ++ (os.flatMap fun o => (allTrees os d).flatMap fun a =>
      (allTrees os d).map fun b => OpTree.bin o a b)

def roundTrips (t : Silmaril.Wasm.IntType) (e : OpTree) : Bool :=
  match RoundTrip.pipeline (treeMod t (e.code t)) with
  | .ok m => reprStr m == reprStr (treeMod t (e.code t))
  | .error _ => false

#guard (allTrees ops 1).all (roundTrips .i32)
#guard (allTrees ops 1).all (roundTrips .i64)
#guard (allTrees [.sub, .mul, .rotl] 2).all (roundTrips .i32)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipelineTests
