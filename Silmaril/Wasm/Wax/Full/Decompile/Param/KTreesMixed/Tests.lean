module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixed.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixed.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs

/-! # Executable regression tests: mixed flat/folded `KTree` bodies

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `KTreesMixed.expr_mix`. Production `Source.expr?` reads the following as the
tree's code (compared by `repr`), in a context with the parameters' locals and the functions
`$f_0 … $f_(n-1)`:
* the all-flat, all-folded and mixed plans of every sample body;
* a deep mix of flat and folded nodes.

A folded call outside the function names is rejected in a mixed plan too. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.Decompile.Param

def ctx (n : Nat) : IdCtx := { locals := [some "x_0", some "x_1"], funcs := kFuncNames n }

def reads {t : IntType} {c : KTree t} (n : Nat) (m : KMix c) : Bool :=
  match Source.expr? (ctx n) m.toks with
  | some e => reprStr e.1 == reprStr c.code
  | none => false

/-- Fold every operand of the root, spelling the root flat. -/
def rootFlat {t : IntType} : (c : KTree t) → KMix c
  | .bin o a b => .bin o (.fold a) (.fold b)
  | .call j a b => .call j (.fold a) (.fold b)
  | c => .fold c

#guard ktreesSample.all fun p => reads 3 (KMix.flat p.2.2)
#guard ktreesSample.all fun p => reads 3 (KMix.fold p.2.2)
#guard ktreesSample.all fun p => reads 3 (rootFlat p.2.2)

-- flat(call(fold(rotl), flat(lit)), fold(param)) under a flat `i64.sub`.
#guard reads 3 (c := KTree.bin (t := .i64) .sub
    (.call 2 (.bin .rotl (.param 1) (.lit 4)) (.lit 9)) (.param 0))
  (.bin .sub (.call 2 (.fold _) (.lit 9)) (.fold _))

-- A folded call to `$f_2` with only `$f_0`, `$f_1` in scope, under a flat operator: rejected.
#guard !reads 2 (c := KTree.bin (t := .i32) .add (.call 2 (.param 0) (.param 1)) (.param 1))
  (.bin .add (.fold _) (.param 1))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedTests
