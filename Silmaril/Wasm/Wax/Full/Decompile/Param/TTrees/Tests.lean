module

import Silmaril.Wasm.Wax.Full.Decompile.Param.TTrees.Defs
import Silmaril.Wasm.Validation.Check.ValidateFinal
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.TTrees.Defs
meta import Silmaril.Wasm.Validation.Check.ValidateFinal

/-! # Executable regression tests: modules whose trees use `local.tee`

These `#guard`s run production `Convert.decompile` and `validate?` in the interpreter. They are
executable evidence on samples, not proofs. They check one direction only: no round trip and no
semantic claim. The kernel-checked witness is `decompile_tees` in `TTrees.Thms`.

* **A good module** with nested `tee` satisfies `ttypesOkL`, validates, and decompiles to exactly
  `ttreesAstL`.
* **`tee` is not hoisted.** Under `sqrt`, `tee x_1 = 4.0` stays inline, where the bare literal
  would be hoisted (`TTree.pw` is checked against production on both).
* **The typing condition is not vacuous.** A `tee` of a local that does not exist, and a `tee`
  whose operand has the wrong type, each fail `ttypesOkL` and production validation. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.TTreesTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def decompilesTo (fs : List (String × TFnL)) (ast : Module Loc) : Bool :=
  match Convert.decompile (ttreesModL fs) with
  | .ok a => a == ast
  | .error _ => false

def validates (fs : List (String × TFnL)) : Bool :=
  (Silmaril.Wasm.Validation.validate? (ttreesModL fs)).isSome

def good : List (String × TFnL) :=
  [("a", ⟨([.int .i32], .int .i32), [.int .i32, .int .i32],
     [(1, .bin .i32 .add (.tee 2 (.local 0)) (.int .i32 1))],
     .bin .i32 .mul (.tee 0 (.local 1)) (.local 2)⟩),
   ("c", ⟨([.int .i32], .int .i32), [.int .i32], [],
     .sel (.tee 1 (.local 0)) (.local 1) (.icmp .i32 .eq (.local 0) (.local 1))⟩)]

def sqrtTee : List (String × TFnL) :=
  [("b", ⟨([.float .f32], .float .f32), [.float .f32], [],
     .funop .f32 .sqrt (.tee 1 (.flt .f32 0x40800000#32))⟩)]

def sqrtLit : List (String × TFnL) :=
  [("b", ⟨([.float .f32], .float .f32), [.float .f32], [],
     .funop .f32 .sqrt (.flt .f32 0x40800000#32)⟩)]

def noLocal : List (String × TFnL) :=
  [("a", ⟨([.int .i32], .int .i32), [], [], .tee 1 (.local 0)⟩)]

def wrongType : List (String × TFnL) :=
  [("a", ⟨([.int .i32], .int .i32), [], [], .tee 0 (.int .i64 3)⟩)]

#guard ttypesOkL good && validates good && decompilesTo good (ttreesAstL good)
#guard decompilesTo sqrtTee (ttreesAstL sqrtTee) &&
  (sqrtTee.map fun p => p.2.toB.stmts.length) == [1]
#guard decompilesTo sqrtLit (ttreesAstL sqrtLit) &&
  (sqrtLit.map fun p => p.2.toB.stmts.length) == [2]
#guard [noLocal, wrongType].all fun fs => !ttypesOkL fs && !validates fs

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.TTreesTests
