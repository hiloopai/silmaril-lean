module

import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs

/-! # Executable regression tests: the conditional driver's Pw instance

These `#guard`s run production `Lower.lowerModule` on the decompiled AST of parameter-write
samples, then production `resolveToCore`. They are executable evidence that the premises of
`lowerModule_pw_of` hold on these samples (production lowering succeeds, and its result resolves
to the module). They are not proofs of `hel` or `hcode`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerComposeTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def lowersAndResolves (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    Bool :=
  match Lower.lowerModule (xtreesAstL [("run", pwFn t ws e)]) with
  | .ok l => match resolveToCore l with
    | .ok w => reprStr w == reprStr (pwMod t ws e)
    | .error _ => false
  | .error _ => false

#guard lowersAndResolves .i32 [(0, .bin .add (.param 0) (.param 1))] (.param 0)
#guard lowersAndResolves .i64
  [(1, .bin .sub (.param 1) (.param 0)), (0, .bin .rotl (.param 0) (.param 1))]
  (.bin .mul (.param 0) (.param 1))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerComposeTests
