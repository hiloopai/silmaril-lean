module

import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallDecompile.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallDecompile.Thms

/-! # `LCall` decompile: kernel-checked instances and executable samples

* **Kernel-checked instances** of `decompile_lcMod` and `lcMod_valid`, with every premise closed
  by `decide`: `decompile_sample`, `sample_valid` and `decompile_single`. `sample` is:
  - `f_0 : i32` declares `x_2`, writes it from a call `f_1(x_0, 7)`, overwrites the parameter
    `x_0` with `x_2.rotl(x_1)`, and returns `f_0(x_0, x_2) + x_2` (a self-call);
  - `f_1 : i32` returns `x_0 - x_1`;
  - `f_2 : i64` declares `x_2` and `x_3`, writes `x_3 := i64::MIN`, then `x_2 := f_2(x_3, x_1)`,
    and returns `x_2 ^ x_3`.
* **Executable samples** (`#guard`, run in the interpreter; evidence on samples, not proofs):
  production `Convert.decompile (lcMod fs)` is `lcAst fs` and production `validate?` accepts the
  module, on `sample` and on a module with one value-only function.
* **Negative fixture**: in `bad`, an `i32` function calls the `i64` function `f_1`.
  `lcCallsOk bad` is false (`bad_not_callsOk`, kernel-checked), and production
  `Convert.decompile` rejects `lcMod bad` with an error, as does production `validate?`. This is
  one fixture, not a general converse.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallDecompileTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `x_2 := f_1(x_0, 7)`, `x_0 := x_2.rotl(x_1)`, value `f_0(x_0, x_2) + x_2`. -/
def fa : LCFn := ⟨.i32, 1,
  [(⟨2, by decide⟩, .call 1 (.local ⟨0, by decide⟩) (.lit 7)),
   (⟨0, by decide⟩, .bin .rotl (.local ⟨2, by decide⟩) (.local ⟨1, by decide⟩))],
  .bin .add (.call 0 (.local ⟨0, by decide⟩) (.local ⟨2, by decide⟩)) (.local ⟨2, by decide⟩),
  by decide⟩

/-- Value `x_0 - x_1`. -/
def fb : LCFn := ⟨.i32, 0, [], .bin .sub (.local ⟨0, by decide⟩) (.local ⟨1, by decide⟩),
  by decide⟩

/-- `x_3 := i64::MIN`, `x_2 := f_2(x_3, x_1)`, value `x_2 ^ x_3`. -/
def fc : LCFn := ⟨.i64, 2,
  [(⟨3, by decide⟩, .lit (BitVec.ofInt 64 (-9223372036854775808))),
   (⟨2, by decide⟩, .call 2 (.local ⟨3, by decide⟩) (.local ⟨1, by decide⟩))],
  .bin .xor (.local ⟨2, by decide⟩) (.local ⟨3, by decide⟩), by decide⟩

def sample : List (String × LCFn) := [("a", fa), ("b", fb), ("c", fc)]

/-- A value-only `i64` function. -/
def single : List (String × LCFn) :=
  [("only", ⟨.i64, 0, [], .bin .mul (.local ⟨1, by decide⟩) (.lit 3), by decide⟩)]

/-- An `i32` function calling the `i64` function `f_1`. -/
def bad : List (String × LCFn) :=
  [("a", ⟨.i32, 0, [], .call 1 (.local ⟨0, by decide⟩) (.local ⟨1, by decide⟩), by decide⟩),
   ("b", ⟨.i64, 0, [], .local ⟨0, by decide⟩, by decide⟩)]

/-- **Kernel-checked**: production decompile of `sample` is `lcAst sample`. -/
theorem decompile_sample : Convert.decompile (lcMod sample) = .ok (lcAst sample) :=
  decompile_lcMod sample (by decide) (by decide) (by decide)

/-- **Kernel-checked**: `lcMod sample` is valid. -/
theorem sample_valid : Silmaril.Wasm.Validation.ModuleValid (lcMod sample) :=
  lcMod_valid sample (by decide) (by decide) (by decide)

/-- **Kernel-checked**: the value-only module decompiles to `lcAst single`. -/
theorem decompile_single : Convert.decompile (lcMod single) = .ok (lcAst single) :=
  decompile_lcMod single (by decide) (by decide) (by decide)

/-- `bad` fails the typing premise, so `decompile_lcMod` does not apply to it. -/
theorem bad_not_callsOk : lcCallsOk bad = false := by decide

meta section

def decompilesOk (fs : List (String × LCFn)) : Bool :=
  match Convert.decompile (lcMod fs) with
  | .ok a => a == lcAst fs
  | .error _ => false

def rejected (fs : List (String × LCFn)) : Bool :=
  match Convert.decompile (lcMod fs) with
  | .ok _ => false
  | .error _ => true

def validates (fs : List (String × LCFn)) : Bool :=
  (Silmaril.Wasm.Validation.validate? (lcMod fs)).isSome

#guard lcCallsOk sample
#guard decompilesOk sample
#guard validates sample
#guard decompilesOk single
#guard validates single
-- The negative fixture: ill-typed, and rejected by production decompile and validation.
#guard !lcCallsOk bad
#guard rejected bad
#guard !validates bad

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallDecompileTests
