module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExpLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstPasses.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstInitElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstGetElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLit.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.GlobalStep.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.InstrItems
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Thms

@[expose] public section

/-! # Proofs: production lowering and resolve of the located exported constant-global module

The unexported module's lane (`ParamGlobalConst{FieldPasses, Module, Resolve}`), with the
global field's `#[export = "n"]` attribute:
1. the production `.global` step at `i32` with that attribute. Production `exports` reads the
   attribute's bytes back as `n` (`String.fromUTF8?` of `n.toUTF8`), and there is no guarded
   export, so the field is emitted with the inline export `[n]`;
2. the two field passes, reusing the type step and the function step of the unexported lane;
3. the module checks: `Check.checkModule` sees the export names `[n, "run"]`, so it needs
   `n ≠ "run"`, its duplicate-export check; every other check is the unexported module's;
4. production `resolveToCore` of `gConstExpLowered n (intSpelling b)`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## 1. The exported `.global` step -/

theorem exports_nameAt (name n : String) (lv lsp : Loc) :
    exports name [exportNameAt n lv lsp] = .ok [n] :=
  exports_kfnAt name n lv lsp

theorem guardedExportFields_nameAt (k : Target.ExternKind) (name n : String) (lv lsp : Loc) :
    guardedExportFields k name [exportNameAt n lv lsp] = .ok [] := by
  simp [guardedExportFields, exportNameAt, pure, Except.pure]

theorem lowerField_global_exp (f : Located (ModuleField Loc)) (l : Loc) (x : Ident) (m : Bool)
    (init : Instr Loc) (n : String) (lv lsp : Loc) (st : FieldState) (C : FieldCtx)
    (hcond : C.opts.owners = none ∨ Conditions.instrItems init = [])
    (hforms : C.opts.collectForms = false)
    (j : TypedInstr) (s1 : Elab.State)
    (hel : ((elabCheckedWith C.cfg ⟨.i32, none⟩ init).run st.env).run {} = .ok (j, s1))
    (hconst : Check.constant ⟨s1.store, {}⟩ (st.env.globals.map fun (g, m, _) => (g, m)) j =
      .ok ())
    (code : List Target.TInstr) (ls : LState)
    (hlow : ((lowerWith C.lanes j).run ⟨s1.store, C.info⟩).run {} = .ok (code, ls)) :
    lowerField f l (.global x m (some .i32) init [exportNameAt n lv lsp]) st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [(x.desc, m, .i32)] }
        defined := st.defined ++ [((x.desc, m, .i32), C.path)]
        out := st.out ++ [.global (some x.desc) (globalType C.info.remap m .i32) code [n]]
        prov := st.prov ++ [.leaf C.run] } := by
  rw [lowerField]
  have hc : (C.opts.owners.isSome && !(Conditions.instrItems init).isEmpty) = false := by
    rcases hcond with h | h <;> simp [h]
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hforms, Bool.false_and, Elab.run, liftDiag]
  have hconst' : Check.constant ⟨s1.store, {}⟩ (st.env.globals.map fun x => (x.1, x.2.1)) j =
      .ok () := by
    rw [← hconst]
  have hres := GlobalStep.resolveValType_i32 f.loc st.env {}
  simp only [ReaderT.run, StateT.run] at hel hlow hres
  simp [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, hres, hel, get, getThe, MonadStateOf.get,
    MonadState.get, StateT.get, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    hconst', hlow, guardedExportFields_nameAt, exports_nameAt, Except.map, Except.mapError]

/-- Exported i32 step for any generated binding and either mutability. -/
theorem namedStep (x : String) (m : Bool) (b : BitVec 32) (n : String)
    (lf lx lo lop li lv la : Loc) (st : FieldState) (C : FieldCtx)
    (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = Elab.configWith fr cd) (hforms : C.opts.collectForms = false) :
    lowerLocatedRec ⟨.global ⟨x, lx⟩ m (some .i32) (intLitAt b lo lop li)
        [exportNameAt n lv la], lf⟩ st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [(x, m, .i32)] }
        defined := st.defined ++ [((x, m, .i32), C.path)]
        out := st.out ++ [.global (some x) ⟨m, .i32⟩ [.const (.i32 (Decompile.Literal.intSpelling b))] [n]]
        prov := st.prov ++ [.leaf C.run] } := by
  rw [lowerLocatedRec]
  exact lowerField_global_exp _ _ ⟨x, lx⟩ m _ n _ _ st C
    (.inr (instrItems_intLitAt b _ _ _)) hforms _ gConstInitState
    (by rw [hcfg]; exact elabChecked_intLitAt fr cd b _ _ _ st.env)
    (constant_typedIntLit _ _ b _ _ _ _ _ rfl) _ _
    (lowerWith_typedIntLit C.lanes _ {} b _ _ _ _ _ rfl rfl (valType_typedIntLeaf C.info b _ _))

/-- The located exported global field's step. -/
theorem globalStep (b : BitVec 32) (n : String) (ls : ConstLocs) (gl : GReadLocs) (el : ExpLocs)
    (st : FieldState) (C : FieldCtx) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = configWith fr cd) (hforms : C.opts.collectForms = false) :
    lowerLocatedRec ⟨.global ⟨"g_0", gl.gId⟩ false (some .i32) (intLitAt b ls.lo ls.lop ls.li)
        [exportNameAt n el.val el.span], gl.gField⟩ st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [("g_0", false, .i32)] }
        defined := st.defined ++ [(("g_0", false, .i32), C.path)]
        out := st.out ++ [gConstExpGlobalField n (Decompile.Literal.intSpelling b)]
        prov := st.prov ++ [.leaf C.run] } :=
  namedStep "g_0" false b n gl.gField gl.gId ls.lo ls.lop ls.li el.val el.span st C fr cd hcfg hforms

/-! ## 2. The two field passes -/

theorem funcSkip (ls : ConstLocs) (gl : GReadLocs) (st : FieldState) (C : FieldCtx)
    (hg : C.globalsOnly = true) :
    lowerLocatedRec ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩)
        (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩ st C =
      .ok st := by
  rw [lowerLocatedRec, lowerField]
  simp [hg, pure, Except.pure]

theorem fieldsRec_single (f : Located (ModuleField Loc)) (st : FieldState) (C : FieldCtx) :
    lowerFieldsRec [f] st C = lowerLocatedRec f st C := by
  simp only [lowerFieldsRec, bind, Except.bind]
  cases lowerLocatedRec f st C <;> rfl

theorem fieldsRec_cons_ok (f : Located (ModuleField Loc)) (fs : List (Located (ModuleField Loc)))
    (st st' : FieldState) (C : FieldCtx) (h : lowerLocatedRec f st C = .ok st') :
    lowerFieldsRec (f :: fs) st C = lowerFieldsRec fs st' C := by
  simp only [lowerFieldsRec, bind, Except.bind, h]

theorem prefixSteps (b : BitVec 32) (n : String) (ls : ConstLocs) (gl : GReadLocs) (el : ExpLocs)
    (C : FieldCtx) (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = configWith fr cd) (hforms : C.opts.collectForms = false)
    (rest : List (Located (ModuleField Loc))) :
    lowerFieldsRec ((gConstExpAstAt b n ls gl el).take 2 ++ rest) { env := E } C =
      lowerFieldsRec rest (gConstExpPrefixState b n C E) C := by
  let st1 : FieldState := { env := E, out := [gConstTypesField], prov := [.leaf C.run] }
  have h1 : lowerLocatedRec ((gConstExpAstAt b n ls gl el)[0]'(by simp [gConstExpAstAt]))
      { env := E } C = .ok st1 :=
    typeStep ls _ C
  have h2 : lowerLocatedRec ((gConstExpAstAt b n ls gl el)[1]'(by simp [gConstExpAstAt])) st1 C =
      .ok (gConstExpPrefixState b n C E) :=
    globalStep b n ls gl el st1 C fr cd hcfg hforms
  exact (fieldsRec_cons_ok _ _ _ _ C h1).trans (fieldsRec_cons_ok _ _ _ _ C h2)

theorem firstPass (b : BitVec 32) (n : String) (ls : ConstLocs) (gl : GReadLocs) (el : ExpLocs)
    (C : FieldCtx) (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = configWith fr cd) (hforms : C.opts.collectForms = false) :
    lowerFields { C with globalsOnly := true } (gConstExpAstAt b n ls gl el) { env := E } =
      .ok (gConstExpPrefixState b n C E) := by
  have hp := prefixSteps b n ls gl el { C with globalsOnly := true } E fr cd hcfg hforms
    [(gConstExpAstAt b n ls gl el)[2]'(by simp [gConstExpAstAt])]
  exact hp.trans ((fieldsRec_single _ _ _).trans (funcSkip ls gl _ _ rfl))

theorem prefix_lookup (b : BitVec 32) (n : String) (C : FieldCtx) (E : ModuleEnv)
    (hE : E.globals.lookup "g_0" = none) (later : List (String × Bool × ValType)) :
    ((gConstExpPrefixState b n C E).env.globals ++ later).lookup "g_0" = some (false, .i32) := by
  simp [gConstExpPrefixState, List.lookup_append, hE]

theorem secondPass (b : BitVec 32) (n : String) (ls : ConstLocs) (gl : GReadLocs) (el : ExpLocs)
    (C : FieldCtx) (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool) (L : GC.LEnv)
    (hcfg : C.cfg = configWith fr cd) (hL : C.lanes = lanesWith L)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false)
    (hforms : C.opts.collectForms = false) (hE : E.globals.lookup "g_0" = none) :
    lowerFields C (gConstExpAstAt b n ls gl el) { env := E } =
      .ok (gConstExpFieldsState b n gl C E) := by
  have hp := prefixSteps b n ls gl el C E fr cd hcfg hforms
    [(gConstExpAstAt b n ls gl el)[2]'(by simp [gConstExpAstAt])]
  have hs : lowerFields C (gConstExpAstAt b n ls gl el) { env := E } =
      lowerLocatedRec ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩)
        (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩
        (gConstExpPrefixState b n C E) C :=
    hp.trans (fieldsRec_single _ _ _)
  rw [hs, lowerLocatedRec_gConstAstAt_func_noOwner_of_global ls gl _ C L hL hown hg hforms false
    (prefix_lookup b n C E hE _)]
  rfl

/-! ## 3. The module -/

section Module

variable (b : BitVec 32) (n : String) (ls : ConstLocs) (gl : GReadLocs) (el : ExpLocs)

theorem checkTypeNames_g : Lower.Check.checkTypeNames (gConstExpAstAt b n ls gl el) = .ok () := by
  simp [Lower.Check.checkTypeNames, gConstExpAstAt, Lower.Check.reservedTypeNames]
  with_unfolding_all rfl
theorem dup_g (hn : n ≠ "run") : Lower.Check.checkModule.dup [n, "run"] = none := by
  simp [Lower.Check.checkModule.dup, hn]
theorem checkModule_g (hn : n ≠ "run") :
    Lower.Check.checkModule (gConstExpAstAt b n ls gl el) = .ok () := by
  have he1 := exports_nameAt "g_0" n el.val el.span
  have he2 : exports "f_0" [exportRunAt ls.attrVal ls.attrSpan] = .ok ["run"] :=
    exports_kfnAt "f_0" "run" ls.attrVal ls.attrSpan
  have hca1 : Lower.Check.checkAttrs ["export"] [exportNameAt n el.val el.span] = .ok () := by
    with_unfolding_all rfl
  have hca2 : Lower.Check.checkAttrs ["export", "start", "priority", "optimization", "run_once"]
      [exportRunAt ls.attrVal ls.attrSpan] = .ok () := by
    with_unfolding_all rfl
  have hok : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  unfold Lower.Check.checkModule
  rw [checkTypeNames_g]
  have hprio : Lower.Check.checkPriority [exportRunAt ls.attrVal ls.attrSpan] = .ok () := by
    with_unfolding_all rfl
  have hd : Lower.Check.checkModule.dup [n, "run"] = none := by
    simp [Lower.Check.checkModule.dup, hn]
  simp only [gConstExpAstAt, List.forIn_cons, List.forIn_nil, Lower.Check.allowedAttrs, he1, he2,
    hca1, hca2, hok, hprio]
  simp [exportRunAt, Lower.Check.reservedTypeNames, hd, pure, Except.pure, hok]
  with_unfolding_all rfl
theorem declares_g : Lower.declaresCustomDescriptors (gConstExpAstAt b n ls gl el) = false := by
  with_unfolding_all rfl
theorem uses_g : Lower.Check.usesCustomDescriptors (gConstExpAstAt b n ls gl el) = false := by
  with_unfolding_all rfl
theorem checkCompact_g (features : List (Silmaril.Wasm.Wax.Full.Feature × Bool)) :
    Lower.DeclaredFeatures.checkCompactImports (gConstExpAstAt b n ls gl el) features = .ok () := by
  with_unfolding_all rfl
theorem compactOn_g (c : Bool) :
    Lower.DeclaredFeatures.compactImportsOn (gConstExpAstAt b n ls gl el) c = c := by
  with_unfolding_all cases c <;> rfl
theorem checkFeatures_g (cliOff enabled : Bool) :
    Lower.Check.checkFeatures (gConstExpAstAt b n ls gl el)
      (Lower.declaresCustomDescriptors (gConstExpAstAt b n ls gl el)) cliOff enabled = .ok () := by
  simp [Lower.Check.checkFeatures, declares_g, uses_g]; rfl
theorem customOn_g (opts : Lower.ModuleOptions) :
    Lower.customDescriptorsOn (gConstExpAstAt b n ls gl el) opts =
      ((opts.features.reverse.find? (·.1 == .customDescriptors)).map (·.2)).getD false := by
  simp [Lower.customDescriptorsOn, declares_g]
theorem collectEnv_g :
    Lower.collectEnv (gConstExpAstAt b n ls gl el) = .ok (constEnvTypes, constEnv) := by
  with_unfolding_all rfl
theorem expandSplices_g :
    Lower.expandSplices (gConstExpAstAt b n ls gl el) = .ok (gConstExpAstAt b n ls gl el) := by
  with_unfolding_all rfl
theorem flatten_g :
    Lower.flattenConditionals (gConstExpAstAt b n ls gl el) = gConstExpAstAt b n ls gl el := by
  with_unfolding_all rfl

theorem passes_g (hn : n ≠ "run") :
    Lower.lowerModuleAll (gConstExpAstAt b n ls gl el) {} = (do
      let pre ← Lower.lowerFields { gConstExpFieldCtxAt b n ls gl el with globalsOnly := true }
        (gConstExpAstAt b n ls gl el) { env := constEnv }
      let st ← Lower.lowerFields
        { gConstExpFieldCtxAt b n ls gl el with
            allDefined := pre.defined, allGlobals := pre.env.globals }
        (gConstExpAstAt b n ls gl el) { env := constEnv }
      postPassOf (gConstExpFieldCtxAt b n ls gl el).info.remap st) := by
  unfold Lower.lowerModuleAll
  have hf := fun c e => checkFeatures_g b n ls gl el c e
  rw [declares_g] at hf
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [expandSplices_g, hb, checkModule_g b n ls gl el hn, flatten_g,
    collectEnv_g, declares_g, checkCompact_g, compactOn_g, customOn_g, hf, pure_bind]
  with_unfolding_all rfl

theorem instrItems_get : [gConstGetAt gl].flatMap Conditions.instrItems = [] := by
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
    (by simp [Conditions.instrChildren])
theorem remap_t0 : (gConstExpFieldCtxAt b n ls gl el).info.remap "t_0" = "t_0" := by
  simp [gConstExpFieldCtxAt, Lower.Reuse.remap]
theorem remap_g0 : (gConstExpFieldCtxAt b n ls gl el).info.remap "g_0" = "g_0" := by
  simp [gConstExpFieldCtxAt, Lower.Reuse.remap]
theorem refs_types : Lower.fieldTypeRefs gConstTypesField = [] := by with_unfolding_all rfl
theorem refs_global (s : String) : Lower.fieldTypeRefs (gConstExpGlobalField n s) = [] := by
  with_unfolding_all rfl
theorem refs_func : Lower.fieldTypeRefs (gConstFuncField id) = ["t_0"] := by with_unfolding_all rfl
theorem instrs_types : Lower.fieldInstrs gConstTypesField = [] := by with_unfolding_all rfl
theorem instrs_global (s : String) :
    Lower.fieldInstrs (gConstExpGlobalField n s) = [.const (.i32 s)] := by
  with_unfolding_all rfl
theorem instrs_func : Lower.fieldInstrs (gConstFuncField id) = [.globalGet (.id "g_0")] := by
  with_unfolding_all rfl
theorem typeRefs_const (s : String) : Lower.typeRefs (.const (.i32 s)) = [] := by
  with_unfolding_all rfl
theorem typeRefs_get : Lower.typeRefs (.globalGet (.id "g_0")) = [] := by with_unfolding_all rfl
theorem foldOrder_nil : Lower.HashOrder.foldOrder ([] : List String) = [] := by
  with_unfolding_all rfl
theorem sentinel_g (s : String) :
    ((gConstExpOut n s).flatMap fun f =>
        Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs).find?
      (·.startsWith "<rec-reuse:") = none := by
  simp [gConstExpOut, refs_types, refs_global, refs_func, instrs_types, instrs_global, instrs_func,
    typeRefs_const, typeRefs_get]
theorem refFuncs_get :
    Lower.refFuncs (Target.preorderList
      [Target.Instr.globalGet (.id "g_0") (R := Target.Spelling.text)]) = [] := by
  with_unfolding_all rfl
theorem refFuncs_const (s : String) :
    Lower.refFuncs [Target.Instr.const (.i32 s) (R := Target.Spelling.text)] = [] := by
  with_unfolding_all rfl
theorem synth_g (s : String) (r : String → String) :
    Lower.synthesizedFields r [] (gConstExpOut n s) = [] := by
  simp [Lower.synthesizedFields, gConstExpOut, refs_types, refs_global, refs_func, instrs_types,
    instrs_global, instrs_func, typeRefs_const, typeRefs_get, foldOrder_nil]
  simp [gConstTypesField, gConstFuncField, gConstExpGlobalField, refFuncs_get,
    foldOrder_nil]
theorem reorder_g (s : String) : Lower.reorderGuarded (gConstExpOut n s) = gConstExpOut n s := by
  with_unfolding_all rfl
theorem reorderNeeded_g (s : String) : Lower.reorderGuardedNeeded (gConstExpOut n s) = false := by
  with_unfolding_all rfl
theorem funcField_id :
    gConstFuncField (gConstExpFieldCtxAt b n ls gl el).info.remap = gConstFuncField id := by
  simp only [gConstFuncField, remap_t0, remap_g0, id]

theorem postPass_g (C : FieldCtx)
    (hC : C.info.remap = (gConstExpFieldCtxAt b n ls gl el).info.remap) (hrun : C.run = 0) :
    postPassOf (gConstExpFieldCtxAt b n ls gl el).info.remap
        (gConstExpFieldsState b n gl C constEnv) =
      .ok (gConstExpLowered n (Decompile.Literal.intSpelling b),
        [.leaf 0, .leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  have hout : (gConstExpFieldsState b n gl C constEnv).out =
      gConstExpOut n (Decompile.Literal.intSpelling b) := by
    simp only [gConstExpFieldsState, gConstExpPrefixState, hC, funcField_id, gConstExpOut,
      List.cons_append, List.nil_append]
  unfold postPassOf
  simp only [hout, sentinel_g, Bool.not_false, synth_g, List.append_nil, reorder_g,
    reorderNeeded_g, List.map_nil]
  simp only [gConstExpFieldsState, gConstExpPrefixState, instrItems_get gl, hrun]
  simp [gConstExpOut, gConstExpLowered, gConstTypesField, gConstFuncField, gConstExpGlobalField,
    pure, Except.pure]

theorem lowerModuleAll_g (hn : n ≠ "run") :
    Lower.lowerModuleAll (gConstExpAstAt b n ls gl el) {} =
      .ok (gConstExpLowered n (Decompile.Literal.intSpelling b),
        [.leaf 0, .leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  rw [passes_g b n ls gl el hn,
    firstPass b n ls gl el (gConstExpFieldCtxAt b n ls gl el) constEnv _ false rfl rfl]
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [hb, secondPass b n ls gl el _ constEnv _ false _ rfl rfl rfl rfl rfl rfl, hb]
  exact postPass_g b n ls gl el _ rfl rfl

theorem lowerModule_g (hn : n ≠ "run") :
    Lower.lowerModule (gConstExpAstAt b n ls gl el) =
      .ok (gConstExpLowered n (Decompile.Literal.intSpelling b)) := by
  unfold Lower.lowerModule Lower.lowerModuleProv
  rw [lowerModuleAll_g b n ls gl el hn]
  rfl

end Module

/-! ## 4. Resolve and the Core projection -/

theorem resolveToCore_gConstExpLowered (n s : String) (v : Nat)
    (h : Resolve.intBits 32 s = .ok v) :
    resolveToCore (gConstExpLowered n s) = .ok (gConstI32Exp v.toUInt32.toBitVec (some n)) := by
  have hc : Resolve.const (.i32 s) = .ok (.i32 v.toUInt32) := by
    simp [Resolve.const, h, bind, Except.bind, pure, Except.pure]
  have hp : ∀ env ls,
      Resolve.plain env ls (.const (.i32 s)) = .ok (.const (.i32 v.toUInt32)) := by
    intro env ls; simp only [Resolve.plain, hc]; rfl
  have hi : ∀ env ls,
      Resolve.instrs env ls [.const (.i32 s)] = pure [.const (.i32 v.toUInt32)] := by
    intro env ls; simp only [Resolve.instrs, Resolve.instr, hp]; rfl
  have hce : ∀ env, Resolve.constExpr env [.const (.i32 s)] = pure [.const (.i32 v.toUInt32)] := by
    intro env; simp only [Resolve.constExpr, hi]; rfl
  have he : SugarExpand.expandChecked (gConstExpLowered n s) = .ok (gConstExpLowered n s) := by
    with_unfolding_all rfl
  have hprep : Resolve.prepared {} (gConstExpLowered n s) = gConstExpLowered n s := by
    with_unfolding_all rfl
  unfold resolveToCore Resolve.module_
  simp only [he, hprep, bind, Except.bind]
  simp only [gConstExpLowered, List.filterMap, List.zipIdx, List.forIn_cons, List.forIn_nil,
    List.mapM_cons, List.mapM_nil, hce]
  with_unfolding_all rfl

theorem resolveToCore_intSpelling (b : BitVec 32) (n : String) :
    resolveToCore (gConstExpLowered n (Decompile.Literal.intSpelling b)) =
      .ok (gConstI32Exp b (some n)) := by
  rw [resolveToCore_gConstExpLowered _ _ _ (Decompile.Literal.intBits_intSpelling (by decide) b),
    toUInt32_toNat_toBitVec]

theorem compileCore_located (b : BitVec 32) (n : String) (ls : ConstLocs) (gl : GReadLocs)
    (el : ExpLocs) (hn : n ≠ "run") :
    Decompile.RoundTrip.compileCore (gConstExpAstAt b n ls gl el) = .ok (gConstI32Exp b (some n)) := by
  rw [compileCore_eq, lowerModule_g b n ls gl el hn]
  exact resolveToCore_intSpelling b n

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpLower
