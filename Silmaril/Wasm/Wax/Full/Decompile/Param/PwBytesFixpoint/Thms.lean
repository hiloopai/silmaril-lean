module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BytesSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwBytesFixpoint

@[expose] public section

/-! # The parameter-write exact-bytes fixpoint, given the lowering premise

For every `pwMod t ws e` within the encoder bound, and **given the lowering premise
`Task.lowerPw t ws e`**, the production chain from the encoder's bytes back to the encoder's
bytes closes. The stages are explicit:

1. the production encoder writes `bs` (`encodeModule?`);
2. production `Convert.decompileBytes` reads `bs` to the canonical AST `A`;
3. production `Render.render` renders `A` as text `str`;
4. production `parseString` parses `str` to `p`;
5. production `RoundTrip.compileCore` (lower, resolve, Core projection) returns `pwMod t ws e`;
6. re-encoding that module gives the **same** bytes `bs`.

**The lowering premise.** `Task.lowerPw` (`PwResolve.Defs`, #8877) says that production
`Lower.lowerModule` maps every AST `SameUpToLoc` `A` to the explicit target `pwLowered t ws e`.
It is an open obligation of the lowering lane (#8894), and this file does not discharge it. The
fixpoint is stated conditionally, following the repository's `Task` convention.

The proof composes merged facts only: the byte and render/parse witnesses
(`pwMod_bytes_renderParse`, #8892) and the conditional production pipeline (`pipeline_pw_of`,
#8877). `sourcePrefix` is deterministic, so the pipeline's parse result is the byte chain's `p`.

**Scope.** Parameter-write modules only, and only bytes the encoder writes. Recompilation of
general XTrees modules is not claimed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Exact-bytes fixpoint for `pwMod`**, given the lowering premise `Task.lowerPw`. -/
theorem pwMod_bytes_fixpoint_of (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree))
    (e : OpTree) (hL : Task.lowerPw t ws e) (hbound : pwBound ws e + 8 < 2 ^ 32) :
    ∃ bs str p, Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod t ws e) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", pwFn t ws e)]) ∧
      Render.render (xtreesAstL [("run", pwFn t ws e)]) = .ok str ∧
      parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (pwMod t ws e) ∧
      Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod t ws e) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwBytesFixpoint.fixpoint_of t ws e hL hbound

/-- The write-free case, given the operator-tree lane's lowering premise `Task.lowerTree`. -/
theorem pwMod_bytes_fixpoint_nil_of (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hL : Task.lowerTree t e) (hsize : instrBound e + 8 < 2 ^ 32) :
    ∃ bs str p, Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod t [] e) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", pwFn t [] e)]) ∧
      Render.render (xtreesAstL [("run", pwFn t [] e)]) = .ok str ∧
      parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (pwMod t [] e) ∧
      Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod t [] e) = .ok bs :=
  pwMod_bytes_fixpoint_of t [] e ((lowerPw_nil_iff t e).mpr hL) (by rw [pwBound_nil]; exact hsize)

end Silmaril.Wasm.Wax.Full.Decompile.Param
