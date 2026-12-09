module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32BodyElab.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32BodyElab

/-! # Production elaboration of the `() → f32` literal body

The `f32` analogue of `I64BodyElab.elabFuncWith_constI64`.

* `castDispatch`: from the one-root entry store `[f32]`, production `elabWith (configWith refs
  false)` elaborates the located literal `f32LitAt b lo lop li lc` to `constF32ElabTyped b lo lop
  li lc`, and the store becomes `f32CastStore`. This holds for every `b : BitVec 32`, both signs,
  and the zero, subnormal, normal, infinite and NaN-payload magnitudes. It is #9363 or #9372 by the
  sign bit, with the classifier discharged by `floatType_f32` (#9370).
* `elabFuncWith_constF32`: production `Elab.run env (elabFuncWith (configWith refs false) [] [.f32]
  [f32LitAt b lo lop li lc] lf none)` returns exactly `[constF32ElabTyped b lo lop li lc]` and the
  store `f32CastStore`. This holds for every `b`, location, module environment and
  function-reference list. The proof composes:
  - the frame setup (`FloatSingleton.elabFuncWith_f32_setup`);
  - one production `seqWith` step;
  - no retag;
  - the function end's `checkValues` of cell `2` against the `f32` result cell `0`.

**Not covered:** lowering, the module driver, and parsing.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32BodyElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem castDispatch (refs : List (String × String × Bool)) (env : ModuleEnv) (s : State)
    (b : BitVec 32) (lo lop li lc : Loc)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabWith (configWith refs false) (f32LitAt b lo lop li lc)).run env).run s =
      .ok (constF32ElabTyped b lo lop li lc, { s with store := F32CastDispatch.f32CastStore }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32BodyElab.castDispatch refs env s b lo lop li lc hs

/-- **The production `() → f32` function on a located `f32` literal body**, every `b`. -/
theorem elabFuncWith_constF32 (refs : List (String × String × Bool)) (env : ModuleEnv)
    (b : BitVec 32) (lo lop li lc lf : Loc) :
    Elab.run env (elabFuncWith (configWith refs false) [] [.f32] [f32LitAt b lo lop li lc] lf
      none) = .ok ([constF32ElabTyped b lo lop li lc], F32CastDispatch.f32CastStore) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32BodyElab.elabFuncWith_constF32 refs env b lo lop li lc
    lf

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32BodyElab
