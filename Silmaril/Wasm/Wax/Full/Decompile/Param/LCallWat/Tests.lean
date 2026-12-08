module

import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallWat.Defs
import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallWat.Defs
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable regression tests: `LCFn` WAT read-back

These `#guard`s run in the interpreter. They are evidence on samples, not proofs. The general
statement is `LCallWat.textCore_renderModule_lcFns`.

On each sample, Wax's native printer returns exactly `multiWatText (lcFns fs)`, and production
`CoreWat.textCore` reads that text as `lcMod fs` (compared by `repr`). The samples cover:
* a declared local written from a call result, read back and overwritten;
* a parameter overwritten;
* mixed widths, with self and cross calls;
* `12` declared locals, so the `(local …)` items wrap;
* a value-only function, and the empty module.

The typing predicate `lcCallsOk` accepts the samples and rejects a call to a function of another
width, or to a missing one.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallWatTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat

def readsBack (fs : List (String × LCFn)) : Bool :=
  match Wat.renderModule .plain (multiLowered (lcFns fs)) with
  | .ok s => s == multiWatText (lcFns fs) &&
      match CoreWat.textCore s with
      | some m => reprStr m == reprStr (lcMod fs)
      | none => false
  | .error _ => false

/-- `x_3 := f_1(x_0, 7)`, `x_2 := x_3 + x_1`, `x_3 := x_3 * x_2`, value `f_0(x_2, x_3)`. -/
def fa : LCFn := ⟨.i32, 2,
  [(⟨3, by decide⟩, .call 1 (.local ⟨0, by decide⟩) (.lit 7)),
   (⟨2, by decide⟩, .bin .add (.local ⟨3, by decide⟩) (.local ⟨1, by decide⟩)),
   (⟨3, by decide⟩, .bin .mul (.local ⟨3, by decide⟩) (.local ⟨2, by decide⟩))],
  .call 0 (.local ⟨2, by decide⟩) (.local ⟨3, by decide⟩), by decide⟩

/-- `x_0 := x_1`, value `x_0`. -/
def fb : LCFn := ⟨.i32, 0, [(⟨0, by decide⟩, .local ⟨1, by decide⟩)], .local ⟨0, by decide⟩,
  by decide⟩

/-- An `i64` function with 12 declared locals: `x_13 := f_2(x_1, x_0)`, value `x_13 - 5`. -/
def fc : LCFn := ⟨.i64, 12,
  [(⟨13, by decide⟩, .call 2 (.local ⟨1, by decide⟩) (.local ⟨0, by decide⟩))],
  .bin .sub (.local ⟨13, by decide⟩) (.lit 5), by decide⟩

def sample : List (String × LCFn) := [("a", fa), ("b", fb), ("c", fc)]

#guard readsBack sample
#guard readsBack [("only", ⟨.i64, 1, [], .bin .xor (.local ⟨2, by decide⟩) (.lit 0), by decide⟩)]
#guard readsBack []
#guard lcCallsOk sample

-- Typing rejects a call from an `i32` function to the `i64` function `f_1`, and a missing target.
#guard !lcCallsOk [("a", ⟨.i32, 0, [], .call 1 (.local ⟨0, by decide⟩) (.lit 1), by decide⟩),
  ("b", ⟨.i64, 0, [], .local ⟨0, by decide⟩, by decide⟩)]
#guard !lcCallsOk [("a", ⟨.i32, 0, [], .call 5 (.local ⟨0, by decide⟩) (.lit 1), by decide⟩)]

-- 12 declared locals: the printer wraps the `(local …)` items.
#guard (match Wat.renderModule .plain (multiLowered (lcFns sample)) with
  | .ok s => (s.splitOn "(local ").length == 15
  | .error _ => false)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallWatTests
