module

import Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

/-! # Executable regression tests: declared-local lowered target

These `#guard`s run production code in the interpreter. They are executable evidence on samples,
not proofs. The modules are compared by their `repr`.

* **Resolve and Core projection:** `resolveToCore (dLowered f)` returns `dMod f`, for one and two
  declared locals and for none. This is what `resolveToCore_dLowered` proves for all inputs.
* **Wrong locals lists are rejected:** with the declared locals dropped, resolution fails on the
  unbound `x_3`. With `x_3` declared twice, the unique lookup of `x_3` fails.
* **The whole pipeline, on samples:** production `RoundTrip.pipeline` (including
  `Lower.lowerModule`) returns `dMod f`. This is consistent with lowering producing `dLowered f` on
  these samples, but it neither proves that nor compares the lowered module with `dLowered f`
  exactly: `Target.Text.Module` has no equality or `Repr` instance to compare with. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.DResolveTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def resolvesTo (m : Target.Text.Module) (f : DFn) : Bool :=
  match resolveToCore m with
  | .ok w => reprStr w == reprStr (dMod f)
  | .error _ => false

def pipelineReturns (f : DFn) : Bool :=
  match RoundTrip.pipeline (dMod f) with
  | .ok w => reprStr w == reprStr (dMod f)
  | .error _ => false

/-- `dLowered f` with its declared locals replaced by `ls`. -/
def withLocals (f : DFn) (ls : List (Option String × Target.TValType)) : Target.Text.Module :=
  { dLowered f with
    fields := (dLowered f).fields.map fun
      | .func n tu _ b ex p => .func n tu ls b ex p
      | fld => fld }

def one : DFn where
  t := .i32
  nl := 1
  ws := [(⟨2, by decide⟩, .bin .add (.param 0) (.param 1))]
  r := ⟨2, by decide⟩
  bounded := by decide
  readAfterWrite := Or.inr (by simp)

def two : DFn where
  t := .i64
  nl := 2
  ws := [(⟨3, by decide⟩, .bin .mul (.param 0) (.param 1)),
    (⟨2, by decide⟩, .bin .sub (.param 1) (.param 0)), (⟨1, by decide⟩, .param 0)]
  r := ⟨3, by decide⟩
  bounded := by decide
  readAfterWrite := Or.inr (by simp)

def zero : DFn := DFn.ofPw .i32 [(1, .bin .sub (.param 1) (.param 0))] 1

#guard resolvesTo (dLowered one) one && resolvesTo (dLowered two) two &&
  resolvesTo (dLowered zero) zero
#guard !resolvesTo (withLocals two []) two
#guard !resolvesTo (withLocals two [(some "x_2", .i64), (some "x_3", .i64), (some "x_3", .i64)]) two
#guard pipelineReturns one && pipelineReturns two && pipelineReturns zero

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.DResolveTests
