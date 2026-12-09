module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFolded.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFolded.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs

/-! # Executable regression tests: folded `KTree` bodies

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `KTreesFolded.expr_ftree`. In a context whose locals are `$x_0`, `$x_1` and
whose functions are `$f_0 … $f_(n-1)`, production `Source.expr?` reads:
* every sample body's folded spelling as its code (compared by `repr`);
* a nested call inside an operator.

A folded call outside the function names is rejected. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.Decompile.Param

def ctx (n : Nat) : IdCtx := { locals := [some "x_0", some "x_1"], funcs := kFuncNames n }

def readsFolded (n : Nat) (f : KFn) : Bool :=
  match Source.expr? (ctx n) [f.2.ftree.sexp] with
  | some e => reprStr e.1 == reprStr f.2.code
  | none => false

#guard ktreesSample.all fun p => readsFolded ktreesSample.length p.2

-- A call nested inside an operator, inside a call.
#guard readsFolded 3 ⟨.i64, .call 2 (.bin .rotl (.param 1) (.call 0 (.lit 5) (.param 0)))
  (.lit (BitVec.ofInt 64 (-9)))⟩

-- A folded call to `$f_2` with only `$f_0` and `$f_1` in scope is rejected.
#guard !readsFolded 2 ⟨.i32, .call 2 (.param 0) (.param 1)⟩

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedTests
