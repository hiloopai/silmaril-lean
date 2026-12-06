module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerSecond.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFieldCtx.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerSecond

/-! # The second field pass on the constant template, with function elaboration isolated

`lowerModuleAll_constAst_fields` reduces the driver to two `lowerFields` passes, and
`lowerFields_globals_constAst` discharges the first: its state has no defined globals and the
environment `constEnv`, whose globals are empty. So the second pass runs under
`{ constFieldCtx b with allDefined := [], allGlobals := [] }`.

`lowerFields_second_constAst`: for every `b`, that pass is exactly

1. the type field again (`constTypesField`, provenance `.leaf 0`), then, for `f_0`:
2. **function elaboration**, left as the production call
   `liftDiag (Elab.run constEnv (elabFuncWith cfg [] [i32] [intLit .i32 b] Loc.dummy none))`
   (no parameters, result `i32`, the literal body), giving `(typed, store)`;
3. `lowerFuncWith` on the typed body, with the template's name, type use and `exportRun`;
4. `guardedExportFields` and `startFields` for `f_0`;
5. the resulting state: the outputs in order, the provenance (`.func 0 (stmtNodes … [])`, the
   function's piece, then one `.leaf 0` per further emitted field), and complete provenance
   exactly when no emitted field is a conditional.

The elaboration and the three field builders are not evaluated: this equation exposes their
exact arguments and the surrounding state, for the function-elaboration lane to discharge.
`stmtNodes` is a `partial def`, so its piece is stated as the production term; the body's
statement items are discharged by `constAst_body_instrItems` (`Param/LowerItems`). Nothing about
`elabFuncWith`, literals or `Elab.run` is stated.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem lowerFields_second_constAst (b : BitVec 32) :
    Lower.lowerFields { constFieldCtx b with allDefined := [], allGlobals := [] } (constAst b)
        { env := constEnv } = (do
      let (typed, store) ← Lower.liftDiag (Elab.run constEnv
        (Elab.elabFuncWith (constFieldCtx b).cfg [] [.i32] [Decompile.Convert.intLit .i32 b]
          Loc.dummy none))
      let field ← Lower.lowerFuncWith (constFieldCtx b).lanes
        ⟨store, { remap := (constFieldCtx b).info.remap,
                  structFields := (constFieldCtx b).info.structFields }⟩
        (Located.noLoc "f_0") (some (Located.noLoc "t_0")) (some ⟨[], [.i32]⟩) typed [exportRun] none
      let guarded ← Lower.guardedExportFields .func "f_0" [exportRun]
      let added := [field] ++ Lower.startFields "f_0" [exportRun] ++ guarded
      pure { env := constEnv, out := constTypesField (constFieldCtx b).info.remap :: added,
             prov := .leaf 0 :: .func 0 (Lower.stmtNodes (fun _ _ => none) []) ::
               List.replicate (added.length - 1) (.leaf 0),
             provComplete := !added.any isModuleIf }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerFields_second_constAst b

/-- **The driver up to function elaboration.** With the globals pass discharged
(`lowerFields_globals_constAst`), `lowerModuleAll (constAst b) {}` is the second pass, whose
form is `lowerFields_second_constAst`, followed by some continuation `K` (the post-pass stages,
not stated). -/
theorem lowerModuleAll_constAst_second (b : BitVec 32) :
    ∃ K : Lower.FieldState → Except String (Target.Text.Module × List Pipeline.Provenance.Piece ×
        Bool × List Lower.FieldForm × List Lower.AliasForm),
      Lower.lowerModuleAll (constAst b) {} =
        Lower.lowerFields { constFieldCtx b with allDefined := [], allGlobals := [] } (constAst b)
          { env := constEnv } >>= K :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModuleAll_constAst_second b

end Silmaril.Wasm.Wax.Full.Decompile.Param
