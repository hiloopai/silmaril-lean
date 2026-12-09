module

import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Defs
import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

/-! # Executable regression tests: parameter-write lowered target and pipeline

These `#guard`s run production code in the interpreter. They are executable evidence on samples,
not proofs. The modules are compared by their `repr`.

* **Resolve and Core projection:** `resolveToCore (pwLowered t ws e)` returns `pwMod t ws e`.
  This is what `resolveToCore_pwLowered` proves for all inputs.
* **The whole pipeline, on samples:** production `RoundTrip.pipeline` (including
  `Lower.lowerModule`) returns `pwMod t ws e`. This is consistent with `Task.lowerPw` on these
  samples, but it neither proves the premise nor compares the lowered module with `pwLowered`
  exactly: `Target.Text.Module` has no equality or `Repr` instance to compare with. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolveTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def resolves (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) : Bool :=
  match resolveToCore (pwLowered t ws e) with
  | .ok w => reprStr w == reprStr (pwMod t ws e)
  | .error _ => false

def pipelineReturns (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) : Bool :=
  match RoundTrip.pipeline (pwMod t ws e) with
  | .ok w => reprStr w == reprStr (pwMod t ws e)
  | .error _ => false

def repW : List (Fin 2 × OpTree) := [(0, .bin .add (.param 0) (.param 1))]
def twoW : List (Fin 2 × OpTree) :=
  [(1, .bin .sub (.param 1) (.param 0)), (0, .bin .rotl (.param 0) (.param 1))]

#guard resolves .i32 repW (.param 0) && resolves .i64 twoW (.bin .mul (.param 0) (.param 1))
#guard pipelineReturns .i32 repW (.param 0) &&
  pipelineReturns .i64 twoW (.bin .mul (.param 0) (.param 1))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolveTests
