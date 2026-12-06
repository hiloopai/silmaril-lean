module

import Silmaril.Wasm.Wax.Full.Decompile.Param.WTrees.Defs
import Silmaril.Wasm.Validation.Check.ValidateFinal
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.WTrees.Defs
meta import Silmaril.Wasm.Validation.Check.ValidateFinal

/-! # Executable regression tests: modules whose bodies write locals before their value

These `#guard`s run production `Convert.decompile` and `validate?` in the interpreter. They are
executable evidence on samples, not proofs, and they check one direction only: no round trip and
no semantic claim. The kernel-checked witness is `decompile_writes` in `WTrees.Thms`.

* **A good module.** It satisfies `wtypesOkL`, validates, and decompiles to exactly
  `wtreesAstL`.
* **Write order matters.** Swapping the two writes of `a` changes production's output, and the
  original AST is not it.
* **The typing condition is not vacuous.** A write to a local that does not exist, and a write
  whose tree has the wrong type, each fail `wtypesOkL` and production validation. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.WTreesTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def decompilesTo (fs : List (String × WFnL)) (ast : Module Loc) : Bool :=
  match Convert.decompile (wtreesModL fs) with
  | .ok a => a == ast
  | .error _ => false

def validates (fs : List (String × WFnL)) : Bool :=
  (Silmaril.Wasm.Validation.validate? (wtreesModL fs)).isSome

def good : List (String × WFnL) :=
  [("a", ⟨([.int .i32], .int .i32), [.int .i32],
     [(1, .bin .i32 .add (.local 0) (.int .i32 1)), (0, .local 1)],
     .bin .i32 .mul (.local 0) (.local 1)⟩),
   ("b", ⟨([.float .f32], .float .f32), [.float .f32],
     [(1, .funop .f32 .sqrt (.flt .f32 0x40800000#32))],
     .fbin .f32 .add (.local 1) (.local 0)⟩)]

def swapped : List (String × WFnL) :=
  [("a", ⟨([.int .i32], .int .i32), [.int .i32],
     [(0, .local 1), (1, .bin .i32 .add (.local 0) (.int .i32 1))],
     .bin .i32 .mul (.local 0) (.local 1)⟩)]

def original : List (String × WFnL) := good.take 1

def noLocal : List (String × WFnL) :=
  [("a", ⟨([.int .i32], .int .i32), [], [(1, .local 0)], .local 0⟩)]

def wrongType : List (String × WFnL) :=
  [("a", ⟨([.int .i32], .int .i32), [], [(0, .int .i64 3)], .local 0⟩)]

#guard wtypesOkL good && validates good && decompilesTo good (wtreesAstL good)
#guard wtypesOkL swapped && decompilesTo swapped (wtreesAstL swapped)
#guard !decompilesTo swapped (wtreesAstL original)
#guard [noLocal, wrongType].all fun fs => !wtypesOkL fs && !validates fs

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.WTreesTests
