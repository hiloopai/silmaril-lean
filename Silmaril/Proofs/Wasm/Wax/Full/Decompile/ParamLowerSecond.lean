module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerSecond.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerItems.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerGlobals.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFieldCtx.Thms

@[expose] public section

/-! # Proofs: the second field pass on the constant template -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem typeStep (b : BitVec 32) : Lower.lowerLocatedRec (Decompile.Convert.L (.type_
      [Decompile.Convert.L (Decompile.Convert.ident "t_0",
        (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))]))
      { env := constEnv } { constFieldCtx b with allDefined := [], allGlobals := [] } =
    .ok { env := constEnv, out := [constTypesField (constFieldCtx b).info.remap],
          prov := [.leaf 0] } := by
  with_unfolding_all rfl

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
             provComplete := !added.any isModuleIf }) := by
  simp only [constAst, typeName_zero, funcName_zero, Lower.lowerFields, Lower.lowerFieldsRec]
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [typeStep, hb]
  have h1 : (constFieldCtx b).globalsOnly = false := rfl
  have h2 : (constFieldCtx b).opts.owners = none := rfl
  have h3 : (constFieldCtx b).run = 0 := rfl
  have h4 : (constFieldCtx b).opts.collectForms = false := rfl
  have h5 : Lower.funcSigOf constEnv.types (some (Decompile.Convert.ident "t_0"))
      (some { params := [], results := [ValType.i32] }) = .ok ⟨[], [.i32]⟩ := rfl
  simp only [Lower.lowerLocatedRec, Decompile.Convert.L, Located.noLoc, Lower.lowerField,
    constAst_body_instrItems, h1, h2, h3, h4, h5, hb, Bool.false_eq_true, ↓reduceIte, pure_bind,
    bind_assoc]
  with_unfolding_all rfl

theorem lowerModuleAll_constAst_second (b : BitVec 32) :
    ∃ K : Lower.FieldState → Except String (Target.Text.Module × List Pipeline.Provenance.Piece ×
        Bool × List Lower.FieldForm × List Lower.AliasForm),
      Lower.lowerModuleAll (constAst b) {} =
        Lower.lowerFields { constFieldCtx b with allDefined := [], allGlobals := [] } (constAst b)
          { env := constEnv } >>= K := by
  obtain ⟨K, hK⟩ := lowerModuleAll_constAst_fields b
  refine ⟨K, ?_⟩
  rw [hK, lowerFields_globals_constAst]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
