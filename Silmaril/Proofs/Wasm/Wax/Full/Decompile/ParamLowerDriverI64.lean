module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFeatures.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.InstrItems
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

/-! # Proofs: the lowering driver on the `i64` constant template, up to the elaboration call

Each driver stage on `constI64AstAt b ls lc`, with the locations symbolic. The stages never
inspect a location, so each closes as on the `i32` template (#8817).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LowerDriverI64

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem constI64AstAt_dummy (b : BitVec 64) :
    constI64AstAt b .dummy Loc.dummy = constModuleAst .i64 (Convert.intLit .i64 b) := by
  simp only [constModuleAst, typeName_zero, funcName_zero]
  with_unfolding_all rfl

theorem expandSplices_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Lower.expandSplices (constI64AstAt b ls lc) = .ok (constI64AstAt b ls lc) := by
  with_unfolding_all rfl

theorem flatten_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Lower.flattenConditionals (constI64AstAt b ls lc) = constI64AstAt b ls lc := by
  with_unfolding_all rfl

theorem checkTypeNames_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Lower.Check.checkTypeNames (constI64AstAt b ls lc) = .ok () := by
  simp [Lower.Check.checkTypeNames, constI64AstAt, constI64Type, Lower.Check.reservedTypeNames]
  with_unfolding_all rfl

theorem checkModule_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Lower.Check.checkModule (constI64AstAt b ls lc) = .ok () := by
  unfold Lower.Check.checkModule
  rw [checkTypeNames_i64]
  with_unfolding_all rfl

theorem collectEnv_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Lower.collectEnv (constI64AstAt b ls lc) = .ok (constI64EnvTypes, constI64Env) := by
  with_unfolding_all rfl


theorem declares_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Lower.declaresCustomDescriptors (constI64AstAt b ls lc) = false := by with_unfolding_all rfl
theorem uses_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Lower.Check.usesCustomDescriptors (constI64AstAt b ls lc) = false := by with_unfolding_all rfl
theorem customOn_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) (opts : Lower.ModuleOptions) :
    Lower.customDescriptorsOn (constI64AstAt b ls lc) opts =
      ((opts.features.reverse.find? (·.1 == .customDescriptors)).map (·.2)).getD false := by
  simp [Lower.customDescriptorsOn, declares_i64]
theorem checkFeatures_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) (cliOff enabled : Bool) :
    Lower.Check.checkFeatures (constI64AstAt b ls lc) (Lower.declaresCustomDescriptors (constI64AstAt b ls lc))
      cliOff enabled = .ok () := by
  simp [Lower.Check.checkFeatures, declares_i64, uses_i64]; rfl
theorem checkCompact_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) (features : List (Silmaril.Wasm.Wax.Full.Feature × Bool)) :
    Lower.DeclaredFeatures.checkCompactImports (constI64AstAt b ls lc) features = .ok () := by
  with_unfolding_all rfl
theorem compactOn_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) (c : Bool) :
    Lower.DeclaredFeatures.compactImportsOn (constI64AstAt b ls lc) c = c := by
  with_unfolding_all cases c <;> rfl

theorem passes_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerModuleAll (constI64AstAt b ls lc) {} = (do
      let pre ← Lower.lowerFields { constI64FieldCtxAt b ls lc with globalsOnly := true } (constI64AstAt b ls lc)
        { env := constI64Env }
      let st ← Lower.lowerFields
        { constI64FieldCtxAt b ls lc with allDefined := pre.defined, allGlobals := pre.env.globals }
        (constI64AstAt b ls lc) { env := constI64Env }
      postPassOf (constI64FieldCtxAt b ls lc).info.remap st) := by
  unfold Lower.lowerModuleAll
  have hf := fun c e => checkFeatures_i64 b ls lc c e
  rw [declares_i64] at hf
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [expandSplices_i64, hb, checkModule_i64, flatten_i64,
    collectEnv_i64, declares_i64, checkCompact_i64, compactOn_i64, customOn_i64, hf, pure_bind]
  with_unfolding_all rfl

theorem globals_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerFields { constI64FieldCtxAt b ls lc with globalsOnly := true } (constI64AstAt b ls lc)
      { env := constI64Env } =
      .ok { env := constI64Env, out := [constI64TypesField (constI64FieldCtxAt b ls lc).info.remap],
            prov := [.leaf 0] } := by
  with_unfolding_all rfl


theorem body_instrItems_i64 (b : BitVec 64) (lo lop li lc : Loc) :
    [i64LitAt b lo lop li lc].flatMap Conditions.instrItems = [] := by
  have hint (s : String) (l : Loc) : Conditions.instrItems (.mk (.int s) l {}) = [] :=
    Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
      (by simp [Conditions.instrChildren])
  have hinner : Conditions.instrItems (intLitAt64 b lo lop li) = [] := by
    unfold intLitAt64
    split
    · exact Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
        (by simp [Conditions.instrChildren, hint])
    · exact hint _ _
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
    (by simp [Conditions.instrChildren, hinner])

theorem typeStep_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) : Lower.lowerLocatedRec
      ⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, constI64Type), ls.tyEntry⟩], ls.tyField⟩
      { env := constI64Env } { constI64FieldCtxAt b ls lc with allDefined := [], allGlobals := [] } =
    .ok { env := constI64Env, out := [constI64TypesField (constI64FieldCtxAt b ls lc).info.remap],
          prov := [.leaf 0] } := by
  with_unfolding_all rfl

theorem second_i64 (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerFields { constI64FieldCtxAt b ls lc with allDefined := [], allGlobals := [] }
        (constI64AstAt b ls lc) { env := constI64Env } = (do
      let (typed, store) ← Lower.liftDiag (Elab.run constI64Env
        (Elab.elabFuncWith (constI64FieldCtxAt b ls lc).cfg [] [.i64] [i64LitAt b ls.lo ls.lop ls.li lc]
          ls.fnField none))
      let field ← Lower.lowerFuncWith (constI64FieldCtxAt b ls lc).lanes
        ⟨store, { remap := (constI64FieldCtxAt b ls lc).info.remap,
                  structFields := (constI64FieldCtxAt b ls lc).info.structFields }⟩
        ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i64]⟩) typed
        [exportRunAt ls.attrVal ls.attrSpan] none
      let guarded ← Lower.guardedExportFields .func "f_0" [exportRunAt ls.attrVal ls.attrSpan]
      let added := [field] ++ Lower.startFields "f_0" [exportRunAt ls.attrVal ls.attrSpan] ++ guarded
      pure { env := constI64Env, out := constI64TypesField (constI64FieldCtxAt b ls lc).info.remap :: added,
             prov := .leaf 0 :: .func 0 (Lower.stmtNodes (fun _ _ => none) []) ::
               List.replicate (added.length - 1) (.leaf 0),
             provComplete := !added.any isModuleIf }) := by
  simp only [constI64AstAt, Lower.lowerFields, Lower.lowerFieldsRec]
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [typeStep_i64, hb]
  have h1 : (constI64FieldCtxAt b ls lc).globalsOnly = false := rfl
  have h2 : (constI64FieldCtxAt b ls lc).opts.owners = none := rfl
  have h3 : (constI64FieldCtxAt b ls lc).run = 0 := rfl
  have h4 : (constI64FieldCtxAt b ls lc).opts.collectForms = false := rfl
  have h5 : Lower.funcSigOf constI64Env.types (some ⟨"t_0", ls.fnTy⟩)
      (some { params := [], results := [ValType.i64] }) = .ok ⟨[], [.i64]⟩ := rfl
  simp only [Lower.lowerLocatedRec, Lower.lowerField,
    body_instrItems_i64, h1, h2, h3, h4, h5, hb, Bool.false_eq_true, ↓reduceIte, pure_bind,
    bind_assoc]
  with_unfolding_all rfl


theorem ctxI64_cfg (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    (constI64FieldCtxAt b ls lc).cfg = Elab.configWith [("f_0", "t_0", false)] false := by
  with_unfolding_all rfl

theorem ctxI64_info (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    (constI64FieldCtxAt b ls lc).info = (constI64FieldCtx b).info := by
  with_unfolding_all rfl

theorem ctxI64_lanes (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    (constI64FieldCtxAt b ls lc).lanes = (constI64FieldCtx b).lanes := rfl

theorem startFields_runAt (lv lsp : Loc) : Lower.startFields "f_0" [exportRunAt lv lsp] = [] := by
  with_unfolding_all rfl

theorem guarded_runAt (lv lsp : Loc) :
    Lower.guardedExportFields .func "f_0" [exportRunAt lv lsp] = .ok [] := by
  with_unfolding_all rfl

theorem lowerModuleAll_constI64AstAt_elab (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerModuleAll (constI64AstAt b ls lc) {} = (do
      let (typed, store) ← Lower.liftDiag (Elab.run constI64Env
        (Elab.elabFuncWith (Elab.configWith [("f_0", "t_0", false)] false) [] [.i64]
          [i64LitAt b ls.lo ls.lop ls.li lc] ls.fnField none))
      let field ← Lower.lowerFuncWith (constI64FieldCtx b).lanes
        ⟨store, { remap := (constI64FieldCtx b).info.remap,
                  structFields := (constI64FieldCtx b).info.structFields }⟩
        ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i64]⟩) typed
        [exportRunAt ls.attrVal ls.attrSpan] none
      postPassOf (constI64FieldCtx b).info.remap
        { env := constI64Env, out := [constI64TypesField (constI64FieldCtx b).info.remap, field],
          prov := [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])],
          provComplete := !([field].any isModuleIf) }) := by
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [passes_i64, globals_i64, hb]
  erw [second_i64]
  rw [ctxI64_cfg, ctxI64_lanes, ctxI64_info]
  simp only [startFields_runAt, guarded_runAt, hb, bind_assoc, pure_bind, List.append_nil]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LowerDriverI64
