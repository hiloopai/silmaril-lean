module

import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Defs
import Silmaril.Wasm.Validation.Check.ValidateFinal
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Defs
meta import Silmaril.Wasm.Validation.Check.ValidateFinal

/-! # Executable regression tests: modules combining direct calls with `local.tee`/`local.set`

These `#guard`s run production `Convert.decompile` and `validate?` in the interpreter. They are
executable evidence on samples, not proofs. They check one direction only: no round trip and no
semantic claim. The kernel-checked witness is `decompile_callTees` in `XTrees.Thms`.

* **A good module** with `tee` inside call operands, a write statement whose tree is a call, and a
  recursive call satisfies `xtypesOkL`, validates, and decompiles to exactly `xtreesAstL`.
* **Operand order matters.** Swapping two call operands that write changes production's output.
* **The typing condition is not vacuous.** Each of these fails `xtypesOkL` and production
  validation:
  - a call with the wrong number of operands;
  - a call to a function that does not exist;
  - a `tee` of a missing local inside a call operand. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def decompilesTo (fs : List (String × XFnL)) (ast : Module Loc) : Bool :=
  match Convert.decompile (xtreesModL fs) with
  | .ok a => a == ast
  | .error _ => false

def validates (fs : List (String × XFnL)) : Bool :=
  (Silmaril.Wasm.Validation.validate? (xtreesModL fs)).isSome

def g : String × XFnL :=
  ("g", ⟨([.int .i32, .int .i32], .int .i32), [], [], .bin .i32 .sub (.local 0) (.local 1)⟩)

def withA (body : XTree) (sets : List (Nat × XTree) := []) : List (String × XFnL) :=
  [g, ("a", ⟨([.int .i32], .int .i32), [.int .i32, .int .i32], sets, body⟩)]

def good : List (String × XFnL) :=
  withA (.call 0 [.tee 0 (.local 1), .call 1 [.tee 2 (.local 0)]])
    [(1, .call 0 [.tee 2 (.local 0), .int .i32 1])]

def fwd : List (String × XFnL) := withA (.call 0 [.tee 1 (.local 0), .tee 2 (.local 0)])
def rev : List (String × XFnL) := withA (.call 0 [.tee 2 (.local 0), .tee 1 (.local 0)])

def arity : List (String × XFnL) := withA (.call 0 [.local 0])
def missingFn : List (String × XFnL) := withA (.call 7 [.local 0, .local 0])
def missingLocal : List (String × XFnL) := withA (.call 0 [.tee 9 (.local 0), .local 0])

#guard xtypesOkL good && validates good && decompilesTo good (xtreesAstL good)
#guard decompilesTo fwd (xtreesAstL fwd) && decompilesTo rev (xtreesAstL rev) &&
  !decompilesTo rev (xtreesAstL fwd)
#guard [arity, missingFn, missingLocal].all fun fs => !xtypesOkL fs && !validates fs

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesTests
