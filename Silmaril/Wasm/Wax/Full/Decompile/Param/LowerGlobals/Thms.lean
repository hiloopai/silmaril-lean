module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerGlobals.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms

/-! # The globals pass on the constant template

`lowerModuleAll_constAst_fields` (`LowerFieldCtx/Thms.lean`) reduces the driver to two
`lowerFields` passes. The first, the globals pass, is discharged here for every `b`:

`lowerFields_globals_constAst`: under `{ constFieldCtx b with globalsOnly := true }`, from
`{ env := constEnv }`, the pass succeeds with the environment unchanged, the single output field
`constTypesField (constFieldCtx b).info.remap` (the type `t_0`), the provenance `[.leaf 0]`, and
every other state field at its default: no module name, no defined globals, complete provenance,
no form or alias batches. The function `f_0` contributes nothing in this pass (`globalsOnly`
skips function bodies).

Exact equation on the production definition, checked by the kernel; no evaluation premise. The
full second pass (function elaboration) and the continuation after it are not stated here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem lowerFields_globals_constAst (b : BitVec 32) :
    Lower.lowerFields { constFieldCtx b with globalsOnly := true } (constAst b) { env := constEnv } =
      .ok { env := constEnv, out := [constTypesField (constFieldCtx b).info.remap],
            prov := [.leaf 0] } := by
  simp only [constAst, typeName_zero, funcName_zero]
  with_unfolding_all rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
