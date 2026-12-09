module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFeatures.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.InstrItems
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPostFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumFinite.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32BodyElab.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32FloatLitCompose.Thms

@[expose] public section

/-! # Proofs: the `f32` constant template, driver to Core, at any locations -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32ModuleLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower


open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem expandSplices_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.expandSplices (constF32AstAt b ls lc) = .ok (constF32AstAt b ls lc) := by
  with_unfolding_all rfl

theorem flatten_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.flattenConditionals (constF32AstAt b ls lc) = constF32AstAt b ls lc := by
  with_unfolding_all rfl

theorem checkTypeNames_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.Check.checkTypeNames (constF32AstAt b ls lc) = .ok () := by
  simp [Lower.Check.checkTypeNames, constF32AstAt, constF32Type, Lower.Check.reservedTypeNames]
  with_unfolding_all rfl

theorem checkModule_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.Check.checkModule (constF32AstAt b ls lc) = .ok () := by
  unfold Lower.Check.checkModule
  rw [checkTypeNames_f32]
  with_unfolding_all rfl

theorem collectEnv_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.collectEnv (constF32AstAt b ls lc) = .ok (constF32EnvTypes, constF32Env) := by
  with_unfolding_all rfl


theorem declares_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.declaresCustomDescriptors (constF32AstAt b ls lc) = false := by with_unfolding_all rfl
theorem uses_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.Check.usesCustomDescriptors (constF32AstAt b ls lc) = false := by with_unfolding_all rfl
theorem customOn_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) (opts : Lower.ModuleOptions) :
    Lower.customDescriptorsOn (constF32AstAt b ls lc) opts =
      ((opts.features.reverse.find? (·.1 == .customDescriptors)).map (·.2)).getD false := by
  simp [Lower.customDescriptorsOn, declares_f32]
theorem checkFeatures_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) (cliOff enabled : Bool) :
    Lower.Check.checkFeatures (constF32AstAt b ls lc) (Lower.declaresCustomDescriptors (constF32AstAt b ls lc))
      cliOff enabled = .ok () := by
  simp [Lower.Check.checkFeatures, declares_f32, uses_f32]; rfl
theorem checkCompact_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) (features : List (Silmaril.Wasm.Wax.Full.Feature × Bool)) :
    Lower.DeclaredFeatures.checkCompactImports (constF32AstAt b ls lc) features = .ok () := by
  with_unfolding_all rfl
theorem compactOn_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) (c : Bool) :
    Lower.DeclaredFeatures.compactImportsOn (constF32AstAt b ls lc) c = c := by
  with_unfolding_all cases c <;> rfl

theorem passes_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerModuleAll (constF32AstAt b ls lc) {} = (do
      let pre ← Lower.lowerFields { constF32FieldCtxAt b ls lc with globalsOnly := true } (constF32AstAt b ls lc)
        { env := constF32Env }
      let st ← Lower.lowerFields
        { constF32FieldCtxAt b ls lc with allDefined := pre.defined, allGlobals := pre.env.globals }
        (constF32AstAt b ls lc) { env := constF32Env }
      postPassOf (constF32FieldCtxAt b ls lc).info.remap st) := by
  unfold Lower.lowerModuleAll
  have hf := fun c e => checkFeatures_f32 b ls lc c e
  rw [declares_f32] at hf
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [expandSplices_f32, hb, checkModule_f32, flatten_f32,
    collectEnv_f32, declares_f32, checkCompact_f32, compactOn_f32, customOn_f32, hf, pure_bind]
  with_unfolding_all rfl

theorem globals_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerFields { constF32FieldCtxAt b ls lc with globalsOnly := true } (constF32AstAt b ls lc)
      { env := constF32Env } =
      .ok { env := constF32Env, out := [constF32TypesField (constF32FieldCtxAt b ls lc).info.remap],
            prov := [.leaf 0] } := by
  with_unfolding_all rfl


theorem body_instrItems_f32 (b : BitVec 32) (lo lop li lc : Loc) :
    [F32BodyElab.f32LitAt b lo lop li lc].flatMap Conditions.instrItems = [] := by
  have hfl (s : String) (l : Loc) : Conditions.instrItems (.mk (.float s) l {}) = [] :=
    Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
      (by simp [Conditions.instrChildren])
  have hneg (s : String) (op : Located UnOp) (l l' : Loc) :
      Conditions.instrItems (.mk (.unOp op (.mk (.float s) l' {})) l {}) = [] :=
    Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
      (by simp [Conditions.instrChildren, hfl])
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  unfold F32BodyElab.f32LitAt F32NegCastDispatch.f32NegCastAt F32NegCastDispatch.negFloatAt
    F32CastDispatch.f32CastAt
  split
  · exact Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
      (by simp [Conditions.instrChildren, hneg])
  · exact Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
      (by simp [Conditions.instrChildren, hfl])

theorem typeStep_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) : Lower.lowerLocatedRec
      ⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, constF32Type), ls.tyEntry⟩], ls.tyField⟩
      { env := constF32Env } { constF32FieldCtxAt b ls lc with allDefined := [], allGlobals := [] } =
    .ok { env := constF32Env, out := [constF32TypesField (constF32FieldCtxAt b ls lc).info.remap],
          prov := [.leaf 0] } := by
  with_unfolding_all rfl

theorem second_f32 (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerFields { constF32FieldCtxAt b ls lc with allDefined := [], allGlobals := [] }
        (constF32AstAt b ls lc) { env := constF32Env } = (do
      let (typed, store) ← Lower.liftDiag (Elab.run constF32Env
        (Elab.elabFuncWith (constF32FieldCtxAt b ls lc).cfg [] [.f32] [F32BodyElab.f32LitAt b ls.lo ls.lop ls.li lc]
          ls.fnField none))
      let field ← Lower.lowerFuncWith (constF32FieldCtxAt b ls lc).lanes
        ⟨store, { remap := (constF32FieldCtxAt b ls lc).info.remap,
                  structFields := (constF32FieldCtxAt b ls lc).info.structFields }⟩
        ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.f32]⟩) typed
        [exportRunAt ls.attrVal ls.attrSpan] none
      let guarded ← Lower.guardedExportFields .func "f_0" [exportRunAt ls.attrVal ls.attrSpan]
      let added := [field] ++ Lower.startFields "f_0" [exportRunAt ls.attrVal ls.attrSpan] ++ guarded
      pure { env := constF32Env, out := constF32TypesField (constF32FieldCtxAt b ls lc).info.remap :: added,
             prov := .leaf 0 :: .func 0 (Lower.stmtNodes (fun _ _ => none) []) ::
               List.replicate (added.length - 1) (.leaf 0),
             provComplete := !added.any isModuleIf }) := by
  simp only [constF32AstAt, Lower.lowerFields, Lower.lowerFieldsRec]
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [typeStep_f32, hb]
  have h1 : (constF32FieldCtxAt b ls lc).globalsOnly = false := rfl
  have h2 : (constF32FieldCtxAt b ls lc).opts.owners = none := rfl
  have h3 : (constF32FieldCtxAt b ls lc).run = 0 := rfl
  have h4 : (constF32FieldCtxAt b ls lc).opts.collectForms = false := rfl
  have h5 : Lower.funcSigOf constF32Env.types (some ⟨"t_0", ls.fnTy⟩)
      (some { params := [], results := [ValType.f32] }) = .ok ⟨[], [.f32]⟩ := rfl
  simp only [Lower.lowerLocatedRec, Lower.lowerField,
    body_instrItems_f32, h1, h2, h3, h4, h5, hb, Bool.false_eq_true, ↓reduceIte, pure_bind,
    bind_assoc]
  with_unfolding_all rfl


theorem ctxF32_cfg (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    (constF32FieldCtxAt b ls lc).cfg = Elab.configWith [("f_0", "t_0", false)] false := by
  with_unfolding_all rfl

theorem ctxF32_info (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    (constF32FieldCtxAt b ls lc).info = (constF32FieldCtx b).info := by
  with_unfolding_all rfl

theorem ctxF32_lanes (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    (constF32FieldCtxAt b ls lc).lanes = (constF32FieldCtx b).lanes := rfl

theorem startFields_runAt (lv lsp : Loc) : Lower.startFields "f_0" [exportRunAt lv lsp] = [] := by
  with_unfolding_all rfl

theorem guarded_runAt (lv lsp : Loc) :
    Lower.guardedExportFields .func "f_0" [exportRunAt lv lsp] = .ok [] := by
  with_unfolding_all rfl

theorem lowerModuleAll_constF32AstAt_elab (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerModuleAll (constF32AstAt b ls lc) {} = (do
      let (typed, store) ← Lower.liftDiag (Elab.run constF32Env
        (Elab.elabFuncWith (Elab.configWith [("f_0", "t_0", false)] false) [] [.f32]
          [F32BodyElab.f32LitAt b ls.lo ls.lop ls.li lc] ls.fnField none))
      let field ← Lower.lowerFuncWith (constF32FieldCtx b).lanes
        ⟨store, { remap := (constF32FieldCtx b).info.remap,
                  structFields := (constF32FieldCtx b).info.structFields }⟩
        ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.f32]⟩) typed
        [exportRunAt ls.attrVal ls.attrSpan] none
      postPassOf (constF32FieldCtx b).info.remap
        { env := constF32Env, out := [constF32TypesField (constF32FieldCtx b).info.remap, field],
          prov := [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])],
          provComplete := !([field].any isModuleIf) }) := by
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [passes_f32, globals_f32, hb]
  erw [second_f32]
  rw [ctxF32_cfg, ctxF32_lanes, ctxF32_info]
  simp only [startFields_runAt, guarded_runAt, hb, bind_assoc, pure_bind, List.append_nil]
  rfl


open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The typing the driver hands to `lowerFuncWith` for the store `store`. -/
abbrev typingF32 (b : BitVec 32) (store : Elab.Store) : Typing :=
  ⟨store, { remap := (constF32FieldCtx b).info.remap,
            structFields := (constF32FieldCtx b).info.structFields }⟩

theorem mapM_singleton_run (lanes : List Lower.LowerLane) (t : Typing) (st : Lower.LState)
    (i : TypedInstr) (c : List Target.TInstr)
    (hi : ((Lower.lowerWith lanes i).run t).run st = .ok (c, st)) :
    (([i].mapM (Lower.lowerWith lanes)).run t).run st = .ok ([c], st) := by
  simp only [List.mapM_cons, List.mapM_nil]
  simp only [ReaderT.run, bind, ReaderT.bind, StateT.bind, StateT.run] at hi ⊢
  simp [hi, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind]

theorem lowerWith_typed (lanes : List Lower.LowerLane) (info : TypeInfo) (st : Lower.LState)
    (b : BitVec 32) (lo lop li lc : Loc) :
    ((Lower.lowerWith lanes (F32BodyElab.constF32ElabTyped b lo lop li lc)).run
      ⟨F32CastDispatch.f32CastStore, info⟩).run st = .ok ([.const (.f32 (f32Text b))], st) := by
  unfold F32BodyElab.constF32ElabTyped f32Text signedText
  split
  · 
    exact F32NegCastLower.lowerWith_f32NegCast lanes _ st _ li {} lop lo {} lc {} rfl rfl
      (F32CastLower.valType_f32CastStore info _ li {})
  · 
    exact F32CastLower.lowerWith_f32Cast lanes _ st _ lo {} lc {} rfl rfl
      (F32CastLower.valType_f32CastStore info _ lo {})

theorem lowerFuncWith_f32 (b : BitVec 32) (lfi lft lv lsp lo lop li lc : Loc) :
    Lower.lowerFuncWith (constF32FieldCtx b).lanes (typingF32 b F32CastDispatch.f32CastStore)
      ⟨"f_0", lfi⟩ (some ⟨"t_0", lft⟩) (some ⟨[], [.f32]⟩)
      [F32BodyElab.constF32ElabTyped b lo lop li lc]
      [exportRunAt lv lsp] none = .ok (constF32FuncField (f32Text b)) := by
  have hB := mapM_singleton_run (constF32FieldCtx b).lanes
    (typingF32 b F32CastDispatch.f32CastStore) { retLabel := none, labels := [] } _ _
    (lowerWith_typed (constF32FieldCtx b).lanes
      { remap := (constF32FieldCtx b).info.remap,
        structFields := (constF32FieldCtx b).info.structFields }
      { retLabel := none, labels := [] } b lo lop li lc)
  have e1 : Lower.index (constF32FieldCtx b).info.remap ⟨"t_0", lft⟩ = .id "t_0" := by
    simp [Lower.index, constF32FieldCtx, constF32FieldCtxAt, Lower.Reuse.remap]
  have e2 : Lower.funcType (constF32FieldCtx b).info.remap ⟨[], [.f32]⟩ = ⟨#[], #[.f32]⟩ := by
    with_unfolding_all rfl
  have e3 : Lower.exports "f_0" [exportRunAt lv lsp] = .ok ["run"] := by with_unfolding_all rfl
  have e4 : Lower.compilationPriority [exportRunAt lv lsp] = none := by with_unfolding_all rfl
  unfold Lower.lowerFuncWith
  simp only [bind, Except.bind]
  simp only [Option.map_some, Option.getD_some, Option.map_none, List.foldl_nil, Option.toList]
  erw [hB]
  simp only [e1, e2, e3, e4]
  rfl

private theorem refs_types (b : BitVec 32) :
    Lower.fieldTypeRefs (constF32TypesField (constF32FieldCtx b).info.remap) = [] := by
  with_unfolding_all rfl
private theorem refs_func (s : String) : Lower.fieldTypeRefs (constF32FuncField s) = ["t_0"] := by
  with_unfolding_all rfl
private theorem instrs_types (b : BitVec 32) :
    Lower.fieldInstrs (constF32TypesField (constF32FieldCtx b).info.remap) = [] := by
  with_unfolding_all rfl
private theorem instrs_func (s : String) :
    Lower.fieldInstrs (constF32FuncField s) = [.const (.f32 s)] := by
  with_unfolding_all rfl
private theorem typeRefs_const (s : String) : Lower.typeRefs (.const (.f32 s)) = [] := by
  with_unfolding_all rfl
private theorem refFuncs_const (s : String) :
    Lower.refFuncs (Target.preorderList [Target.Instr.const (.f32 s) (R := Target.Spelling.text)]) =
      [] := by
  with_unfolding_all rfl
private theorem foldOrder_nil : Lower.HashOrder.foldOrder ([] : List String) = [] := by
  with_unfolding_all rfl

theorem synthesizedFields_f32 (b : BitVec 32) (s : String) :
    Lower.synthesizedFields (constF32FieldCtx b).info.remap []
      [constF32TypesField (constF32FieldCtx b).info.remap, constF32FuncField s] = [] := by
  simp [Lower.synthesizedFields, refs_types, refs_func, instrs_types, instrs_func, typeRefs_const,
    foldOrder_nil]
  simp [constF32TypesField, constF32FuncField, refFuncs_const, foldOrder_nil]

private theorem isModuleIf_func (s : String) : isModuleIf (constF32FuncField s) = false := rfl

theorem postPass_f32 (b : BitVec 32) (s : String) :
    postPassOf (constF32FieldCtx b).info.remap
      { env := constF32Env,
        out := [constF32TypesField (constF32FieldCtx b).info.remap, constF32FuncField s],
        prov := [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])],
        provComplete := !([constF32FuncField s].any isModuleIf) } =
      .ok ({ name := none,
             fields := [constF32TypesField (constF32FieldCtx b).info.remap, constF32FuncField s] },
           [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  have hno : ∀ f ∈ [constF32TypesField (constF32FieldCtx b).info.remap, constF32FuncField s],
      NoImportIf f := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact ⟨rfl, rfl⟩
  unfold postPassOf
  simp only [synthesizedFields_f32, List.append_nil, Bool.not_false]
  rw [reorderGuarded_of_noImportIf _ hno, reorderGuardedNeeded_of_noImportIf _ hno]
  simp [refs_types, refs_func, instrs_types, instrs_func, typeRefs_const, isModuleIf_func]
  rfl

theorem types_eq (b : BitVec 32) (s : String) :
    ({ name := none,
       fields := [constF32TypesField (constF32FieldCtx b).info.remap, constF32FuncField s] } :
      Target.Text.Module) = constF32Lowered s := by
  with_unfolding_all rfl

theorem lowerModuleAll_constF32AstAt (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerModuleAll (constF32AstAt b ls lc) {} =
      .ok (constF32Lowered (f32Text b),
        [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [lowerModuleAll_constF32AstAt_elab,
    F32BodyElab.elabFuncWith_constF32 _ constF32Env b ls.lo ls.lop ls.li lc ls.fnField]
  simp only [Lower.liftDiag, Except.mapError, hb]
  erw [lowerFuncWith_f32 b ls.fnId ls.fnTy ls.attrVal ls.attrSpan ls.lo ls.lop ls.li lc]
  simp only [hb]
  rw [postPass_f32, types_eq]


theorem resolveToCore_constF32Lowered_of (s : String) (v : Nat)
    (h : Resolve.floatBits .f32 s = .ok v) :
    resolveToCore (constF32Lowered s) = .ok (constF32 v.toUInt32.toBitVec) := by
  have hc : Resolve.const (.f32 s) = .ok (.f32 v.toUInt32) := by
    simp [Resolve.const, h, bind, Except.bind, pure, Except.pure]
  have hp : ∀ env ls, Resolve.plain env ls (.const (.f32 s)) = .ok (.const (.f32 v.toUInt32)) := by
    intro env ls; simp only [Resolve.plain, hc]; rfl
  have hi : ∀ env ls, Resolve.instrs env ls [.const (.f32 s)] = pure [.const (.f32 v.toUInt32)] := by
    intro env ls; simp only [Resolve.instrs, Resolve.instr, hp]; rfl
  have he : SugarExpand.expandChecked (constF32Lowered s) = .ok (constF32Lowered s) := by
    with_unfolding_all rfl
  have hprep : Resolve.prepared {} (constF32Lowered s) = constF32Lowered s := by
    with_unfolding_all rfl
  unfold resolveToCore Resolve.module_
  simp only [he, hprep, bind, Except.bind]
  simp only [constF32Lowered, constF32FuncField, List.filterMap, List.zipIdx, List.forIn_cons,
    List.forIn_nil, hi]
  with_unfolding_all rfl

theorem resolveToCore_constF32Lowered (b : BitVec 32) :
    resolveToCore (constF32Lowered (f32Text b)) = .ok (constF32 b) := by
  have hu : b.toNat.toUInt32.toBitVec = b := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.toUInt32, UInt32.ofNat]
  have hbits : Resolve.floatBits .f32 (f32Text b) = .ok b.toNat := floatBits_decompiled .f32 b
  have := resolveToCore_constF32Lowered_of (f32Text b) b.toNat hbits
  rw [hu] at this
  exact this

theorem lowerModule_constF32AstAt (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerModule (constF32AstAt b ls lc) = .ok (constF32Lowered (f32Text b)) := by
  unfold Lower.lowerModule Lower.lowerModuleProv
  rw [lowerModuleAll_constF32AstAt]
  rfl

theorem compileCore_constF32AstAt (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    RoundTrip.compileCore (constF32AstAt b ls lc) = .ok (constF32 b) := by
  rw [compileCore_eq, lowerModule_constF32AstAt]
  exact resolveToCore_constF32Lowered b

theorem f32LitAt_dummy (b : BitVec 32) :
    F32BodyElab.f32LitAt b Loc.dummy Loc.dummy Loc.dummy Loc.dummy = Convert.floatLit .f32 b := by
  unfold F32BodyElab.f32LitAt
  split
  · rename_i hn; exact (F32FloatLitCompose.floatLit_f32_neg b hn).symm
  · rename_i hn; exact (F32FloatLitCompose.floatLit_f32_pos b (by simpa using hn)).symm

theorem constF32AstAt_dummy (b : BitVec 32) :
    constF32AstAt b .dummy Loc.dummy = constModuleAst .f32 (Convert.floatLit .f32 b) := by
  rw [← f32LitAt_dummy]
  simp only [constModuleAst, typeName_zero, funcName_zero]
  with_unfolding_all rfl

theorem compileCore_constF32 (b : BitVec 32) :
    RoundTrip.compileCore (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok (constF32 b) := by
  rw [← constF32AstAt_dummy]
  exact compileCore_constF32AstAt b .dummy Loc.dummy

theorem lowerModule_constF32 (b : BitVec 32) :
    Lower.lowerModule (constModuleAst .f32 (Convert.floatLit .f32 b)) =
      .ok (constF32Lowered (f32Text b)) := by
  rw [← constF32AstAt_dummy]
  exact lowerModule_constF32AstAt b .dummy Loc.dummy

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32ModuleLower
