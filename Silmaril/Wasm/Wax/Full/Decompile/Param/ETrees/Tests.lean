module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs
import Silmaril.Wasm.Validation.Check.ValidateFinal
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs
meta import Silmaril.Wasm.Validation.Check.ValidateFinal

/-! # Executable regression tests: numeric-signature modules with direct calls

These `#guard`s run in the interpreter. They are executable evidence only, not proofs. (The
kernel-checked witnesses are `decompile_hetero` and `decompile_recursive` in `ETrees.Thms`.)

* A four-function module: a duplicate signature, a heterogeneous call `f_0(5, x_0 + (1 : i64),
  x_1)`, a three-operand self-call, and a zero-argument self-call under `-`. Production
  `Convert.decompile` gives `etreesAst`, and production validation accepts it.
* The typing condition is not vacuous. Swapped operand types, a missing callee and an
  out-of-range local each fail `typesOk`, and production validation rejects each module.
* Argument order: swapping two operands changes the expected AST. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ETreesTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def sA : NumSig := ([.int .i32, .int .i64, .float .f64], .int .i64)
def sB : NumSig := ([.int .i64, .float .f64], .int .i64)
def sC : NumSig := ([], .int .i32)

def mixed : List (String × EFn) :=
  [("a", (sA, .local 1)),
   ("b", (sB, .call 0 [.int .i32 5, .bin .i64 .add (.local 0) (.int .i64 1), .local 1])),
   ("c", (sA, .call 2 [.local 0, .local 1, .local 2])),
   ("d", (sC, .bin .i32 .sub (.call 3 []) (.int .i32 (BitVec.ofInt 32 (-1)))))]

def swapped : List (String × EFn) := [("a", (sB, .call 0 [.local 1, .local 0]))]
def missing : List (String × EFn) := [("a", (sC, .call 5 []))]
def outOfRange : List (String × EFn) := [("a", (([.int .i32], .int .i32), .local 1))]

def decompilesOk (fs : List (String × EFn)) : Bool :=
  match Convert.decompile (etreesMod fs) with
  | .ok a => a == etreesAst fs
  | .error _ => false

def validates (fs : List (String × EFn)) : Bool :=
  (Silmaril.Wasm.Validation.validate? (etreesMod fs)).isSome

#guard typesOk mixed
#guard decompilesOk mixed
#guard validates mixed
#guard [swapped, missing, outOfRange].all fun fs => !typesOk fs && !validates fs
#guard !((ETree.call 0 [.local 0, .local 1]).wax == (ETree.call 0 [.local 1, .local 0]).wax)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.ETreesTests
