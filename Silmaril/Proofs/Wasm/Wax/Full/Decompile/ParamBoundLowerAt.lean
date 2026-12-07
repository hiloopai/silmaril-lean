module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerCompose.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerDriver
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerCompose
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTreeLowerCompose
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabTypedEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.TreeLowerCompose.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Thms

@[expose] public section

/-! # Proofs: the lowering driver at the located shell, and `Task.lowerTree`

1. Every driver stage on `boundModuleAstAt t ls ws`, with the shell locations `ls` and the body
   `ws` symbolic (`*_at`), as `LowerDriverConst` does for the constant template. The stages
   never inspect a location.
2. `lowerModule_boundModuleAstAt_of`: the conditional driver at the located shell. It has the
   same premises as `lowerModule_boundModuleAst_of`, stated over the located context.
3. `reuse_at`, `remap_at_eq`: the located context's type-name reuse, and so its `remap`, is the
   unlocated one. The lowered module is therefore location-free.
4. For rotation-free operator trees of depth at most `99999`, every premise is discharged at the
   relocated body (`lowerModule_at_tree`), using the elaboration lane's
   `elabFuncWith_shaped_typedInt` and `OpTree.shaped_of_reloc`, and `mapM_typedAt_entry_code` with
   `noHints_of_reloc`. With the shell inversion `sameUpToLoc_boundModuleAst_iff`, this is
   `lowerTree_of`, and with `LexInt.renderLexTree`, `pipeline_treeMod`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerAtP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerComposeP

variable (t : Silmaril.Wasm.IntType) (ls : BoundLocs) (ws : List (Instr Loc))

theorem lanes_at : (boundFieldCtxAt t ls ws).lanes = Lower.lanesWith (boundL t) := rfl

theorem collectEnv_at :
    Lower.collectEnv (boundModuleAstAt t ls ws) = .ok (boundEnvTypesAt t ls, boundEnvAt t ls) := by
  cases t <;> simp only [boundModuleAstAt, boundSigAt, typeName_zero, funcName_zero,
    localName_zero', localName_one', treeSign, boundEnvAt, boundEnvTypesAt, boundTypeT0At] <;>
    with_unfolding_all rfl

theorem expandSplices_at :
    expandSplices (boundModuleAstAt t ls ws) = .ok (boundModuleAstAt t ls ws) := by
  cases t <;> with_unfolding_all rfl

theorem checkTypeNames_at : Check.checkTypeNames (boundModuleAstAt t ls ws) = .ok () := by
  cases t <;>
  simp [Check.checkTypeNames, boundModuleAstAt, boundSigAt, exportRunAt, typeName_zero,
    funcName_zero, localName_zero', localName_one', Check.reservedTypeNames] <;>
  with_unfolding_all rfl

theorem checkModule_at : Check.checkModule (boundModuleAstAt t ls ws) = .ok () := by
  unfold Check.checkModule
  rw [checkTypeNames_at]
  cases t <;> simp only [boundModuleAstAt, boundSigAt, typeName_zero, funcName_zero,
    localName_zero', localName_one'] <;> with_unfolding_all rfl

theorem hasConditionalField_at : hasConditionalField (boundModuleAstAt t ls ws) = false := rfl

theorem flattenConditionals_at :
    flattenConditionals (boundModuleAstAt t ls ws) = boundModuleAstAt t ls ws :=
  flattenConditionals_of_hasConditionalField (hasConditionalField_at t ls ws)

theorem declaresCustomDescriptors_at :
    declaresCustomDescriptors (boundModuleAstAt t ls ws) = false := by
  cases t <;> with_unfolding_all rfl

theorem checkFeatures_at (cliOff enabled : Bool) :
    Check.checkFeatures (boundModuleAstAt t ls ws)
      (declaresCustomDescriptors (boundModuleAstAt t ls ws))
      cliOff enabled = .ok () := by
  cases t <;> simp [Check.checkFeatures] <;> with_unfolding_all rfl

theorem checkCompactImports_at (features : List (Feature × Bool)) :
    DeclaredFeatures.checkCompactImports (boundModuleAstAt t ls ws) features = .ok () := by
  cases t <;> with_unfolding_all rfl

theorem compactImportsOn_at (c : Bool) :
    DeclaredFeatures.compactImportsOn (boundModuleAstAt t ls ws) c = c := by
  cases t <;> with_unfolding_all cases c <;> rfl

theorem featureAnnotations_at : featureAnnotations (boundModuleAstAt t ls ws) = .ok [] := by
  cases t <;> with_unfolding_all rfl

theorem lowerModuleAll_at_passes :
    Lower.lowerModuleAll (boundModuleAstAt t ls ws) {} = (do
      let pre ← Lower.lowerFields { boundFieldCtxAt t ls ws with globalsOnly := true }
        (boundModuleAstAt t ls ws)
        { env := boundEnvAt t ls }
      let st ← Lower.lowerFields
        { boundFieldCtxAt t ls ws with allDefined := pre.defined, allGlobals := pre.env.globals }
        (boundModuleAstAt t ls ws) { env := boundEnvAt t ls }
      postPassOf (boundFieldCtxAt t ls ws).info.remap st) := by
  unfold Lower.lowerModuleAll
  have hf := fun c e => checkFeatures_at t ls ws c e
  rw [declaresCustomDescriptors_at] at hf
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [expandSplices_at, hb, checkModule_at, flattenConditionals_at,
    collectEnv_at, declaresCustomDescriptors_at, checkCompactImports_at,
    compactImportsOn_at, hf, pure_bind, featureAnnotations_at]
  with_unfolding_all rfl

/-- The type field of `boundModuleAstAt t ls ws`. -/
def boundTypeSrcAt : Located (ModuleField Loc) :=
  (boundModuleAstAt t ls []).head (by simp [boundModuleAstAt])

/-- The function field of `boundModuleAstAt t ls ws`. -/
def boundFieldAt : Located (ModuleField Loc) :=
  ⟨.func ⟨Convert.funcName 0, ls.fnId⟩ (some ⟨Convert.typeName 0, ls.fnTy⟩)
      (some (boundSigAt t ls)) (none, ws) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩

theorem boundModuleAstAt_split :
    boundModuleAstAt t ls ws = [boundTypeSrcAt t ls, boundFieldAt t ls ws] := rfl

theorem lowerFields_globals_at_body (C : FieldCtx) (st : FieldState) :
    lowerFields { C with globalsOnly := true } (boundModuleAstAt t ls ws) st =
      lowerFields { C with globalsOnly := true } (boundModuleAstAt t ls []) st := by
  simp only [lowerFields, boundModuleAstAt, lowerFieldsRec, bind_pure]
  congr 1
  funext st1
  rw [lowerLocatedRec, lowerLocatedRec]
  exact lowerField_func_globalsOnly _ _ _ _ _ _ _ _ _ _ _ rfl

theorem lowerFields_globals_at :
    Lower.lowerFields { boundFieldCtxAt t ls ws with globalsOnly := true }
      (boundModuleAstAt t ls ws)
      { env := boundEnvAt t ls } =
      .ok { env := boundEnvAt t ls, out := [boundTypesField t (boundFieldCtxAt t ls ws).info.remap],
            prov := [.leaf 0] } := by
  rw [lowerFields_globals_at_body]
  cases t <;> simp only [boundModuleAstAt, boundSigAt, typeName_zero, funcName_zero,
    localName_zero', localName_one'] <;> with_unfolding_all rfl

theorem lowerFields_second_at :
    Lower.lowerFields { boundFieldCtxAt t ls ws with allDefined := [], allGlobals := [] }
        (boundModuleAstAt t ls ws) { env := boundEnvAt t ls } =
      Lower.FuncOwner.funcStep (boundFieldAt t ls ws) ⟨Convert.funcName 0, ls.fnId⟩
        (some ⟨Convert.typeName 0, ls.fnTy⟩) (some (boundSigAt t ls)) none ws
        [exportRunAt ls.attrVal ls.attrSpan]
        { env := boundEnvAt t ls, out := [boundTypesField t (boundFieldCtxAt t ls ws).info.remap],
          prov := [.leaf 0] }
        { boundFieldCtxAt t ls ws with allDefined := [], allGlobals := [] } []
        (fun _ _ => none) := by
  rw [boundModuleAstAt_split]
  simp only [Lower.lowerFields, Lower.lowerFieldsRec, bind_pure]
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  have htype : Lower.lowerLocatedRec (boundTypeSrcAt t ls) { env := boundEnvAt t ls }
      { boundFieldCtxAt t ls ws with allDefined := [], allGlobals := [] } =
      .ok { env := boundEnvAt t ls, out := [boundTypesField t (boundFieldCtxAt t ls ws).info.remap],
            prov := [.leaf 0] } := by
    cases t <;> simp only [boundTypeSrcAt, boundModuleAstAt, boundSigAt, typeName_zero,
      funcName_zero, localName_zero', localName_one'] <;> with_unfolding_all rfl
  rw [htype, hb, boundFieldAt, Lower.lowerLocatedRec]
  exact Lower.FuncOwner.lowerField_func_noOwner _ _ _ _ _ _ _ _ _ _ rfl rfl

theorem funcSigOf_at : Lower.funcSigOf (boundEnvAt t ls).types
    (some ⟨Convert.typeName 0, ls.fnTy⟩) (some (boundSigAt t ls)) = .ok (boundSigAt t ls) := by
  cases t <;> simp only [typeName_zero] <;> with_unfolding_all rfl

theorem remap_t0_at : (boundFieldCtxAt t ls ws).info.remap "t_0" = "t_0" := by
  unfold boundFieldCtxAt
  simp [Lower.Reuse.remap, t0_notFunc]

theorem funcType_boundSigAt (remap : String → String) :
    Lower.funcType remap (boundSigAt t ls) = Lower.funcType remap (treeSign t) := by
  cases t <;> rfl

theorem hex_at (lv lsp : Loc) :
    Lower.exports (Convert.funcName 0) [exportRunAt lv lsp] = .ok ["run"] := by
  with_unfolding_all rfl
theorem hpri_at (lv lsp : Loc) : Lower.compilationPriority [exportRunAt lv lsp] = none := by
  with_unfolding_all rfl
theorem hg_at (lv lsp : Loc) :
    guardedExportFields Target.ExternKind.func (Convert.funcName 0) [exportRunAt lv lsp] =
      .ok [] := by
  with_unfolding_all rfl
theorem hs_at (lv lsp : Loc) : startFields (Convert.funcName 0) [exportRunAt lv lsp] = [] := by
  with_unfolding_all rfl

theorem lowerFuncWith_at (L : GC.LEnv) (typed : List TypedInstr) (store : Elab.Store)
    (info : TypeInfo) (cs : List (List Target.TInstr)) (st : LState)
    (hcode : ((typed.mapM (Lower.lowerWith (Lower.lanesWith L))).run ⟨store, info⟩).run
      (Fragment.lowerEntry none (treeSign t).params) = .ok (cs, st)) :
    Lower.lowerFuncWith (Lower.lanesWith L) ⟨store, info⟩ ⟨Convert.funcName 0, ls.fnId⟩
      (some ⟨Convert.typeName 0, ls.fnTy⟩) (some (boundSigAt t ls)) typed
      [exportRunAt ls.attrVal ls.attrSpan] none =
      .ok (boundFuncOut t info.remap st.allocated.reverse cs.flatten) := by
  show (do
      let (code, st') ←
        ((typed.mapM (Lower.lowerWith (Lower.lanesWith L))).run ⟨store, info⟩).run
        (Fragment.lowerEntry none (boundSigAt t ls).params)
      let tu : Target.TTypeUse :=
        (some (Lower.index info.remap ⟨Convert.typeName 0, ls.fnTy⟩),
        some (Lower.funcType info.remap (boundSigAt t ls)))
      return Target.Text.ModuleField.func (some (Convert.funcName 0)) tu
        st'.allocated.reverse code.flatten
        (← Lower.exports (Convert.funcName 0) [exportRunAt ls.attrVal ls.attrSpan])
        (Lower.compilationPriority [exportRunAt ls.attrVal ls.attrSpan])) = _
  rw [lowerEntry_boundSigAt, hcode]
  simp [bind, Except.bind, pure, Except.pure, hex_at, hpri_at, funcType_boundSigAt, boundFuncOut,
    Lower.index, Convert.ident, Convert.L, Located.noLoc]

theorem lowerModule_boundModuleAstAt_of
    (typed : List TypedInstr) (store : Elab.Store) (cs : List (List Target.TInstr)) (st : LState)
    (hel : Elab.run { boundEnvAt t ls with globals := [] }
      (Elab.elabFuncWith (boundFieldCtxAt t ls ws).cfg ((boundSigAt t ls).params.map (·.desc))
        (boundSigAt t ls).results ws ls.fnField none) = .ok (typed, store))
    (hcode : ((typed.mapM (Lower.lowerWith (boundFieldCtxAt t ls ws).lanes)).run
      ⟨store, { (boundFieldCtxAt t ls ws).info with sideRemap := fun _ _ => none }⟩).run
      (Fragment.lowerEntry none (treeSign t).params) = .ok (cs, st))
    (hrefs : ∀ i ∈ Target.preorderList cs.flatten, Lower.typeRefs i = [])
    (hls : ∀ l ∈ st.allocated.reverse, Lower.valRef l.2 = [])
    (hfun : Lower.refFuncs (Target.preorderList cs.flatten) = []) :
    Lower.lowerModule (boundModuleAstAt t ls ws) =
      .ok { name := none, fields := [boundTypesField t (boundFieldCtxAt t ls ws).info.remap,
        boundFuncOut t (boundFieldCtxAt t ls ws).info.remap st.allocated.reverse cs.flatten] } := by
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  let inf : TypeInfo := { (boundFieldCtxAt t ls ws).info with sideRemap := fun _ _ => none }
  have hA := lowerFuncWith_at t ls (boundL t) typed store inf cs st
    (by rw [← lanes_at t ls ws]; exact hcode)
  unfold Lower.lowerModule Lower.lowerModuleProv
  rw [lowerModuleAll_at_passes, lowerFields_globals_at, hb]
  erw [lowerFields_second_at]
  simp only [Lower.FuncOwner.funcStep, funcSigOf_at, hb]
  have hel' : liftDiag (Elab.run { boundEnvAt t ls with globals := [] }
      (Elab.elabFuncWith (boundFieldCtxAt t ls ws).cfg ((boundSigAt t ls).params.map (·.desc))
        (boundSigAt t ls).results ws (boundFieldAt t ls ws).loc)) = .ok (typed, store) := by
    show liftDiag _ = _
    rw [show (boundFieldAt t ls ws).loc = ls.fnField from rfl, hel]; rfl
  have hA' : lowerFuncWith (boundFieldCtxAt t ls ws).lanes ⟨store, inf⟩
      ⟨Convert.funcName 0, ls.fnId⟩ (some ⟨Convert.typeName 0, ls.fnTy⟩)
      (some (boundSigAt t ls)) typed [exportRunAt ls.attrVal ls.attrSpan] =
      .ok (boundFuncOut t (boundFieldCtxAt t ls ws).info.remap st.allocated.reverse cs.flatten) :=
    hA
  erw [hel']
  simp only [hb]
  erw [hA']
  simp only [hb, hg_at, hs_at, List.append_nil, List.cons_append, List.nil_append, pure_bind]
  obtain ⟨rt, hrt⟩ := boundTypesField_types t (boundFieldCtxAt t ls ws).info.remap
  rw [hrt]
  have hremap := remap_t0_at t ls ws
  have hr := refs_out t (boundFieldCtxAt t ls ws).info.remap st.allocated.reverse cs.flatten hremap
    hrefs hls
  have hty : Lower.fieldTypeRefs (.types rt) ++
      (Lower.fieldInstrs (.types rt)).flatMap Lower.typeRefs = [] := by
    simp [Lower.fieldTypeRefs, Lower.fieldTypeRefsRev, Lower.fieldTypeRefsLeaf, Lower.fieldInstrs,
      Lower.fieldInstrsRev, Lower.fieldInstrsLeaf]
  have hsy := synth_out t (boundFieldCtxAt t ls ws).info.remap st.allocated.reverse cs.flatten rt
    hremap hrefs hls hfun
  have hro := reorder_out t (boundFieldCtxAt t ls ws).info.remap st.allocated.reverse cs.flatten rt
  simp only [postPassOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, hty, hr,
    List.nil_append, Bool.not_false]
  have hfind : List.find? (fun x => x.startsWith "<rec-reuse:") ["t_0"] = none := by
    simp [List.find?, t0_notRec]
  rw [hfind]
  simp only [hsy, List.append_nil, hro]
  rfl

theorem reuse_at (ws' : List (Instr Loc)) :
    (boundFieldCtxAt t ls ws).reuse = (boundFieldCtx t ws').reuse := by
  cases t <;> with_unfolding_all rfl


theorem remap_at_eq (ws' : List (Instr Loc)) :
    (boundFieldCtxAt t ls ws).info.remap = (boundFieldCtx t ws').info.remap :=
  congrArg Lower.Reuse.remap (reuse_at t ls ws ws')

theorem lowerModule_at_tree (e : OpTree) (hr : e.NoRot) (hd : e.depth ≤ 99999) (i : Instr Loc)
    (hbs : relocInstr ⟨0, 0⟩ i = relocInstr ⟨0, 0⟩ e.wax) :
    Lower.lowerModule (boundModuleAstAt t ls [i]) =
      .ok { name := none, fields := [boundTypesField t (boundFieldCtx t [e.wax]).info.remap,
        boundFuncOut t (boundFieldCtx t [e.wax]).info.remap [] (e.tcode t)] } := by
  have hsh := OpTree.shaped_of_reloc _ e hr i hbs
  obtain ⟨st, hrun, -, -, hty⟩ := elabFuncWith_shaped_typedInt (boundFieldCtxAt t ls [i]).cfg
    { boundEnvAt t ls with globals := [] } t hsh hd ls.fnField
    ⟨Convert.localName 0, ls.x0⟩ ⟨Convert.localName 1, ls.x1⟩ rfl rfl
    { (boundFieldCtxAt t ls [i]).info with sideRemap := fun _ _ => none }
  have hcode := mapM_typedAt_entry_code (boundFieldCtxAt t ls [i]).lanes _ t e i 3
    (by unfold Lower.dispatchFuel; omega) hsh hty (noHints_of_reloc _ e i hr hbs)
  have hc : [e.tcode t].flatten = pwTcode t [] e := by simp [pwTcode]
  have h := lowerModule_boundModuleAstAt_of t ls [i] _ st [e.tcode t]
    (Fragment.lowerEntry none (treeSign t).params) hrun hcode
    (by rw [hc]; exact hrefs_pw t [] e)
    (by rw [Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerComposeP.entry_alloc]; simp)
    (by rw [hc]; exact hfun_pw t [] e)
  rw [h, Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerComposeP.entry_alloc,
    remap_at_eq t ls [i] [e.wax]]
  simp

theorem out_tree (e : OpTree) (hr : e.NoRot) (hd : e.depth ≤ 99999) :
    ({ name := none, fields := [boundTypesField t (boundFieldCtx t [e.wax]).info.remap,
        boundFuncOut t (boundFieldCtx t [e.wax]).info.remap [] (e.tcode t)] } :
      Target.Text.Module) = treeLowered t e := by
  have h0 : Lower.lowerModule (treeAst t e) = .ok (treeLowered t e) := by
    obtain ⟨st, hrun, -, -, hty⟩ := elabFuncWith_shaped_typedInt (boundFieldCtx t [e.wax]).cfg
      { boundEnv t with globals := [] } t (OpTree.shaped_wax e hr) hd Loc.dummy
      (Convert.ident (Convert.localName 0)) (Convert.ident (Convert.localName 1)) rfl rfl
      { (boundFieldCtx t [e.wax]).info with sideRemap := fun _ _ => none }
    exact lowerModule_treeAst_wax_of t e 3 st hr hrun (by unfold Lower.dispatchFuel; omega) hty
  have h1 := lowerModule_at_tree t .dummy e hr hd e.wax rfl
  rw [boundModuleAstAt_dummy, ← treeAst_eq_boundModuleAst, h0] at h1
  exact (Except.ok.inj h1).symm

theorem lowerTree_of (e : OpTree) (hr : e.NoRot) (hd : e.depth ≤ 99999) : Task.lowerTree t e := by
  intro p hp
  rw [treeAst_eq_boundModuleAst] at hp
  obtain ⟨ls, bs, rfl, hbs⟩ := (sameUpToLoc_boundModuleAst_iff t [e.wax] p).mp hp
  rcases bs with _ | ⟨i, _ | _⟩ <;> simp [relocInstrs] at hbs
  rw [lowerModule_at_tree t ls e hr hd i hbs, out_tree t e hr hd]

theorem pipeline_treeMod (e : OpTree) (hr : e.NoRot) (hd : e.depth ≤ 99999) :
    RoundTrip.pipeline (treeMod t (e.code t)) = .ok (treeMod t (e.code t)) :=
  pipeline_treeMod_of t e (LexInt.renderLexTree t e) (lowerTree_of t e hr hd)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerAtP
