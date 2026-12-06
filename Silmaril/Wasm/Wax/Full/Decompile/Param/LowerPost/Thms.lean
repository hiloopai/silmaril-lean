module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerGlobals.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerPost

/-! # The lowering driver on the constant template, with its continuation explicit

* `lowerModuleAll_constAst_passes`: `Lower.lowerModuleAll (constAst b) {}` is exactly the two
  `lowerFields` passes followed by the explicit continuation `postPassOf` (no existential).
* `startFields_exportRun`, `guardedExportFields_exportRun`: the template's `export = "run"`
  attribute yields no start field and no guarded export field.
* `lowerModuleAll_constAst_elab`: with both passes discharged (`lowerFields_globals_constAst`,
  `lowerFields_second_constAst`) and those two builders evaluated, the whole driver is the
  production function-elaboration call, then `lowerFuncWith`, then `postPassOf` on the exact
  state: the type field and the function field, provenance `[.leaf 0, .func 0 (stmtNodes …)]`,
  complete when the function field is not a conditional.

For every `b`, checked by the kernel; no evaluation premise. `Elab.run`/`elabFuncWith`,
`lowerFuncWith`, and the post-pass helpers applied to the symbolic function field
(`synthesizedFields`, `reorderGuarded`, `fieldTypeRefs`, `fieldInstrs`) are not evaluated, and
`stmtNodes` (a `partial def`) stays symbolic.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem lowerModuleAll_constAst_passes (b : BitVec 32) :
    Lower.lowerModuleAll (constAst b) {} = (do
      let pre ← Lower.lowerFields { constFieldCtx b with globalsOnly := true } (constAst b)
        { env := constEnv }
      let st ← Lower.lowerFields
        { constFieldCtx b with allDefined := pre.defined, allGlobals := pre.env.globals }
        (constAst b) { env := constEnv }
      postPassOf (constFieldCtx b).info.remap st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModuleAll_constAst_passes b

theorem startFields_exportRun : Lower.startFields "f_0" [exportRun] = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.startFields_exportRun

theorem guardedExportFields_exportRun : Lower.guardedExportFields .func "f_0" [exportRun] = .ok [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.guardedExportFields_exportRun

theorem lowerModuleAll_constAst_elab (b : BitVec 32) :
    Lower.lowerModuleAll (constAst b) {} = (do
      let (typed, store) ← Lower.liftDiag (Elab.run constEnv
        (Elab.elabFuncWith (constFieldCtx b).cfg [] [.i32] [Decompile.Convert.intLit .i32 b]
          Loc.dummy none))
      let field ← Lower.lowerFuncWith (constFieldCtx b).lanes
        ⟨store, { remap := (constFieldCtx b).info.remap,
                  structFields := (constFieldCtx b).info.structFields }⟩
        (Located.noLoc "f_0") (some (Located.noLoc "t_0")) (some ⟨[], [.i32]⟩) typed [exportRun] none
      postPassOf (constFieldCtx b).info.remap
        { env := constEnv, out := [constTypesField (constFieldCtx b).info.remap, field],
          prov := [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])],
          provComplete := !([field].any isModuleIf) }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModuleAll_constAst_elab b

end Silmaril.Wasm.Wax.Full.Decompile.Param
