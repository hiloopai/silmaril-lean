module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFn.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLFnLower
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLFnResolve

@[expose] public section

/-! # `LFn`: lowering, resolution to Core, and the production pipeline

These are the declared-local lowering lane's results for the source lane's `LFn` profile. In
`LFn`, writes and the result are `LTree`s that may read any parameter or declared local.

* `lowerL_of`: **`Task.lowerL`.** Production `Lower.lowerModule` maps every module `SameUpToLoc`
  the decompiled AST to exactly `lLowered f`. It is the source lane's `ast_l_dlBody` (AST =
  `boundModuleAst t (dlBody …)`) composed with the driver seam `lowerModule_dlBody` (#9386) and
  `out_l`. The write indices are `Fin (2 + nl)`, forgotten to `Nat`, so the seam's range premise
  holds by construction.
* `resolveToCore_lLowered`: production resolution and Core projection of `lLowered f` give
  exactly `lMod f`. This follows `DResolve` (#8897) with `LTree` code: leaves resolve in the
  local space `x_0, …, x_{nl+1}` and project through `Convert.idx` (`LFn.bounded`).
* `pipeline_l`: production `RoundTrip.pipeline (lMod f) = .ok (lMod f)`, through the source
  lane's `roundTrip_sourcePrefix_l` (decompile, render, parse) and `compileCore` (lower, resolve,
  Core projection).

**Premises, all explicit:**
* every write's tree is rotation-free (`NoRot`) with `depth ≤ 99997`;
* the result tree is rotation-free with `depth ≤ 99999`;
* `LFn`'s own `bounded : 2 + nl < 2 ^ 32`;
* write indices in range, by the `Fin` type.

No read-before-write condition is needed: integer locals have a default value, so the checker
accepts every read (#9338). The round trip is structural, through production's own stages. There
is no semantic claim, and byte re-encoding is a separate follow-up. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The `LFn` lowering premise**, for rotation-free trees within the production fuel. -/
theorem lowerL_of (f : LFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997)
    (her : f.e.NoRot) (hed : f.e.depth ≤ 99999) : Task.lowerL f :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLFnLower.lowerL_of f hwr hwd her hed

/-- **Resolution and Core projection** of the lowered target give the module. -/
theorem resolveToCore_lLowered (f : LFn) : resolveToCore (lLowered f) = .ok (lMod f) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLFnResolve.resolveToCore_lLowered f

/-- The production pipeline returns the module, given the lowering premise. -/
theorem pipeline_l_of (f : LFn) (hL : Task.lowerL f) :
    RoundTrip.pipeline (lMod f) = .ok (lMod f) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLFnResolve.pipeline_l_of f hL

/-- **The production pipeline returns the `LFn` module**, for rotation-free trees within the
production fuel. -/
theorem pipeline_l (f : LFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997)
    (her : f.e.NoRot) (hed : f.e.depth ≤ 99999) : RoundTrip.pipeline (lMod f) = .ok (lMod f) :=
  pipeline_l_of f (lowerL_of f hwr hwd her hed)

end Silmaril.Wasm.Wax.Full.Decompile.Param
