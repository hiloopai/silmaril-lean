module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFieldCtx.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerFieldCtx

/-! # The lowering driver up to its two field passes, on the constant template

`lowerModuleAll_constAst_fields`: for every `b`, `Lower.lowerModuleAll (constAst b) {}` is
exactly the two production `lowerFields` passes, with the context `constFieldCtx b` and the
initial state `{ env := constEnv }`:

1. the globals pass, `{ constFieldCtx b with globalsOnly := true }`;
2. the full pass, with that pass's globals (`allDefined := pre.defined`,
   `allGlobals := pre.env.globals`);

followed by some continuation `K` of the second pass's state. Every stage before the first
pass is discharged by the earlier equations (`expandSplices_constAst`, `checkModule_constAst`,
`flattenConditionals_constAst`, `collectEnv_constAst`, the feature equations, and the
configuration, reuse and type-information expressions in `constFieldCtx`).

**What is not claimed.** `K` is existential: nothing is stated about the stages after the
second pass (the rec-sentinel check, synthesized fields, feature annotations, reordering,
provenance). Nothing is stated about `lowerFields` itself, body lowering, literals or
`Elab.run`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem lowerModuleAll_constAst_fields (b : BitVec 32) :
    ∃ K : Lower.FieldState → Except String (Target.Text.Module × List Pipeline.Provenance.Piece ×
        Bool × List Lower.FieldForm × List Lower.AliasForm),
      Lower.lowerModuleAll (constAst b) {} = (do
        let pre ← Lower.lowerFields { constFieldCtx b with globalsOnly := true } (constAst b)
          { env := constEnv }
        let st ← Lower.lowerFields
          { constFieldCtx b with allDefined := pre.defined, allGlobals := pre.env.globals }
          (constAst b) { env := constEnv }
        K st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModuleAll_constAst_fields b

end Silmaril.Wasm.Wax.Full.Decompile.Param
