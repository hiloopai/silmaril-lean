module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerSecond.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriver.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFeatures.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerGlobals.Thms

@[expose] public section

/-! # Proofs: the driver with its continuation explicit, on the constant template -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem lowerModuleAll_constAst_passes (b : BitVec 32) :
    Lower.lowerModuleAll (constAst b) {} = (do
      let pre ← Lower.lowerFields { constFieldCtx b with globalsOnly := true } (constAst b)
        { env := constEnv }
      let st ← Lower.lowerFields
        { constFieldCtx b with allDefined := pre.defined, allGlobals := pre.env.globals }
        (constAst b) { env := constEnv }
      postPassOf (constFieldCtx b).info.remap st) := by
  unfold Lower.lowerModuleAll
  have hf := fun c e => checkFeatures_constAst b c e
  rw [declaresCustomDescriptors_constAst] at hf
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [expandSplices_constAst, hb, checkModule_constAst, flattenConditionals_constAst,
    collectEnv_constAst, declaresCustomDescriptors_constAst, checkCompactImports_constAst,
    compactImportsOn_constAst, customDescriptorsOn_constAst, hf, pure_bind]
  with_unfolding_all rfl

theorem startFields_exportRun : Lower.startFields "f_0" [exportRun] = [] := by
  with_unfolding_all rfl

theorem guardedExportFields_exportRun : Lower.guardedExportFields .func "f_0" [exportRun] = .ok [] := by
  with_unfolding_all rfl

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
          provComplete := !([field].any isModuleIf) }) := by
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [lowerModuleAll_constAst_passes, lowerFields_globals_constAst, hb]
  erw [lowerFields_second_constAst]
  simp only [startFields_exportRun, guardedExportFields_exportRun, hb, bind_assoc, pure_bind,
    List.append_nil]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
