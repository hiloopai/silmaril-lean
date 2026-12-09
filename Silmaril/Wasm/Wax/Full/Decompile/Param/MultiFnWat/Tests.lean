module

import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWat.Defs
import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWat.Defs
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable regression tests: multi-function WAT read-back with declared locals

These `#guard`s run in the interpreter. They are evidence on samples, not proofs. The general
statements are `MultiFnWat.textCore_renderModule_multiLowered` and
`MultiFnWat.textCore_renderModule_ktreesLocals`.

On each sample, Wax's native printer (`Wat.renderModule .plain`) returns exactly
`multiWatText fs`, and production `CoreWat.textCore` reads that text as the expected Core module
(compared by `repr`). The samples cover:
* the `KTree` family with mixed widths, cross-function and self calls, and `0`, `3` and `25`
  declared locals. At `25` the printer's `fill` wraps the `(local …)` items over several lines;
* a function list with no declared locals, which agrees with `ktreesMod`;
* the empty module;
* a non-ASCII, quoted and escaped export name;
* a body outside the `KTree` family that writes and reads a declared local (`local.set $x_3`,
  `local.get $x_3`) and calls a function. It reads as `multiMod` with the matching code.

Negative controls: a call to a function index outside the module, and a read of a local outside
the declared locals, are both rejected by `textCore`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWatTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat

/-- Printer output is `multiWatText`, and `textCore` reads it as `m` (by `repr`). -/
def readsAs (fs : List (String × MFn)) (m : Silmaril.Wasm.Module) : Bool :=
  match Wat.renderModule .plain (multiLowered fs) with
  | .ok s => s == multiWatText fs &&
      match CoreWat.textCore s with
      | some m' => reprStr m' == reprStr m
      | none => false
  | .error _ => false

def kl (fs : List (String × Nat × KFn)) : Bool := readsAs (ktreesLocals fs) (ktreesLocalsMod fs)

def sample : List (String × Nat × KFn) :=
  [("a", 3, ⟨.i32, .call 2 (.param 0) (.bin .add (.lit 5) (.param 1))⟩),
   ("b", 25, ⟨.i64, .bin .mul (.call 1 (.param 1) (.param 0)) (.lit 7)⟩),
   ("c", 0, ⟨.i32, .bin .sub (.param 1) (.call 0 (.param 0) (.lit 0xffffffff))⟩)]

#guard kl sample
#guard kl []
#guard kl [("hé\"\\\n😀", 1, ⟨.i64, .call 0 (.param 1) (.lit 5)⟩)]

-- With no declared locals the family is the `KTree` profile: same Core module as `ktreesMod`.
#guard reprStr (ktreesLocalsMod (sample.map fun p => (p.1, 0, p.2.2))) ==
  reprStr (ktreesMod (sample.map fun p => (p.1, p.2.2)))

-- 25 declared locals: the printer wraps the `(local …)` items over several lines.
#guard (match Wat.renderModule .plain (multiLowered (ktreesLocals sample)) with
  | .ok s => (s.splitOn "(local ").length == 29
  | .error _ => false)

/-- A body outside the `KTree` family: write and read a declared local, then call `$f_0`. -/
def lb : List Target.TInstr :=
  [.localGet (.id "x_0"), .localSet (.id "x_3"), .localGet (.id "x_3"), .localGet (.id "x_1"),
   .call (.id "f_0")]

def lcode : List Silmaril.Wasm.Instr :=
  [.localGet ⟨⟨0, by decide⟩⟩, .localSet ⟨⟨3, by decide⟩⟩, .localGet ⟨⟨3, by decide⟩⟩,
   .localGet ⟨⟨1, by decide⟩⟩, .call ⟨⟨0, by decide⟩⟩]

#guard readsAs [("w", ⟨.i32, 2, lb⟩)] (multiMod [("w", ⟨.i32, 2, lb⟩)] fun _ => lcode)

-- A call to `$f_3` in a one-function module is rejected.
#guard (match Wat.renderModule .plain
    (multiLowered [("w", ⟨.i32, 2, [.localGet (.id "x_0"), .localGet (.id "x_1"),
      .call (.id "f_3")]⟩)]) with
  | .ok s => (CoreWat.textCore s).isNone
  | .error _ => false)

-- A read of `$x_4` with only `$x_0 … $x_3` in scope is rejected.
#guard (match Wat.renderModule .plain
    (multiLowered [("w", ⟨.i32, 2, [.localGet (.id "x_4")]⟩)]) with
  | .ok s => (CoreWat.textCore s).isNone
  | .error _ => false)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWatTests
