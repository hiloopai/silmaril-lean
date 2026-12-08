module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpLower.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64Lower
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstExpLower

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: production lowering and resolve of the located exported `i64` constant global

The unexported `i64` module's lane (`ParamGlobalConstI64Lower`, #9825), with the global field's
`#[export = "n"]` attribute handled as in the exported `i32` lane (`ParamGlobalConstExpLower`,
#9889):
1. the production `.global` step at `i64` with that attribute. Production `exports` reads the
   attribute's bytes back as `n`, and there is no guarded export, so the field is emitted with
   the inline export `[n]`. The initializer's checked elaboration (`.number` or `.largeInt`),
   `Check.constant` and lowering are the `i64` lane's lemmas;
2. the two field passes, reusing the `i64` type step and function step;
3. the module checks: `Check.checkModule` sees the export names `[n, "run"]`, so it needs
   `n ≠ "run"`, its duplicate-export check; every other check is the unexported module's;
4. production `resolveToCore` of `gConstI64ExpLowered n (intSpelling b)`.

Every dispatcher fuel (`Elab.dispatchFuel`, `Lower.dispatchFuel`) is production's own constant,
unfolded inside the reused lemmas; no statement here takes a fuel argument. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## 1. The exported `.global` step at `i64` -/

theorem lowerField_global_exp64 (f : Located (ModuleField Loc)) (l : Loc) (x : Ident) (m : Bool)
    (init : Instr Loc) (n : String) (lv lsp : Loc) (st : FieldState) (C : FieldCtx)
    (hcond : C.opts.owners = none ∨ Conditions.instrItems init = [])
    (hforms : C.opts.collectForms = false)
    (j : TypedInstr) (s1 : Elab.State)
    (hel : ((elabCheckedWith C.cfg ⟨.i64, none⟩ init).run st.env).run {} = .ok (j, s1))
    (hconst : Check.constant ⟨s1.store, {}⟩ (st.env.globals.map fun (g, m, _) => (g, m)) j =
      .ok ())
    (code : List Target.TInstr) (ls : LState)
    (hlow : ((lowerWith C.lanes j).run ⟨s1.store, C.info⟩).run {} = .ok (code, ls)) :
    lowerField f l (.global x m (some .i64) init [exportNameAt n lv lsp]) st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [(x.desc, m, .i64)] }
        defined := st.defined ++ [((x.desc, m, .i64), C.path)]
        out := st.out ++ [.global (some x.desc) (globalType C.info.remap m .i64) code [n]]
        prov := st.prov ++ [.leaf C.run] } := by
  rw [lowerField]
  have hc : (C.opts.owners.isSome && !(Conditions.instrItems init).isEmpty) = false := by
    rcases hcond with h | h <;> simp [h]
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hforms, Bool.false_and, Elab.run, liftDiag]
  have hconst' : Check.constant ⟨s1.store, {}⟩ (st.env.globals.map fun x => (x.1, x.2.1)) j =
      .ok () := by
    rw [← hconst]
  have hres := resolveValType_i64 st.env f.loc {}
  simp only [ReaderT.run, StateT.run] at hel hlow
  simp [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, hres, hel, get, getThe, MonadStateOf.get,
    MonadState.get, StateT.get, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    hconst', hlow, GlobalConstExpLower.guardedExportFields_nameAt,
    GlobalConstExpLower.exports_nameAt, Except.map, Except.mapError]

/-- The located exported `i64` global field's step. -/
theorem globalStep (b : BitVec 64) (n : String) (ls : ConstLocs) (gl : GReadLocs) (el : ExpLocs)
    (st : FieldState) (C : FieldCtx) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = configWith fr cd) (hforms : C.opts.collectForms = false) :
    lowerLocatedRec ⟨.global ⟨"g_0", gl.gId⟩ false (some .i64) (intLitAt64 b ls.lo ls.lop ls.li)
        [exportNameAt n el.val el.span], gl.gField⟩ st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [("g_0", false, .i64)] }
        defined := st.defined ++ [(("g_0", false, .i64), C.path)]
        out := st.out ++ [gConstI64ExpGlobalField n (Decompile.Literal.intSpelling b)]
        prov := st.prov ++ [.leaf C.run] } := by
  rw [lowerLocatedRec]
  exact lowerField_global_exp64 _ _ ⟨"g_0", gl.gId⟩ false _ n _ _ st C
    (.inr (GlobalConstI64Lower.instrItems_intLitAt64 b _ _ _)) hforms _ gConstI64InitState
    (by rw [hcfg]; exact GlobalConstI64Lower.checked_intLitAt64 fr cd b _ _ _ st.env)
    (GlobalConstI64Lower.constant_typedI64Inner _ _ b _ _ _ _ _ rfl) _ _
    (GlobalConstI64Lower.lowerWith_typedI64Inner C.lanes _ {} b _ _ _ _ _ rfl rfl
      (GlobalConstI64Lower.valType_leaf C.info b _ _))

/-! ## 2. The two field passes -/

theorem prefixSteps (b : BitVec 64) (n : String) (ls : ConstLocs) (gl : GReadLocs) (el : ExpLocs)
    (C : FieldCtx) (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = configWith fr cd) (hforms : C.opts.collectForms = false)
    (rest : List (Located (ModuleField Loc))) :
    lowerFieldsRec ((gConstI64ExpAstAt b n ls gl el).take 2 ++ rest) { env := E } C =
      lowerFieldsRec rest (gConstI64ExpPrefixState b n C E) C := by
  let st1 : FieldState := { env := E, out := [gConstI64TypesField], prov := [.leaf C.run] }
  have h1 : lowerLocatedRec ((gConstI64ExpAstAt b n ls gl el)[0]'(by simp [gConstI64ExpAstAt]))
      { env := E } C = .ok st1 :=
    GlobalConstI64Lower.typeStep ls _ C
  have h2 : lowerLocatedRec ((gConstI64ExpAstAt b n ls gl el)[1]'(by simp [gConstI64ExpAstAt]))
      st1 C = .ok (gConstI64ExpPrefixState b n C E) :=
    globalStep b n ls gl el st1 C fr cd hcfg hforms
  exact (GlobalConstI64Lower.fieldsRec_cons_ok _ _ _ _ C h1).trans
    (GlobalConstI64Lower.fieldsRec_cons_ok _ _ _ _ C h2)

theorem firstPass (b : BitVec 64) (n : String) (ls : ConstLocs) (gl : GReadLocs) (el : ExpLocs)
    (C : FieldCtx) (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = configWith fr cd) (hforms : C.opts.collectForms = false) :
    lowerFields { C with globalsOnly := true } (gConstI64ExpAstAt b n ls gl el) { env := E } =
      .ok (gConstI64ExpPrefixState b n C E) := by
  have hp := prefixSteps b n ls gl el { C with globalsOnly := true } E fr cd hcfg hforms
    [(gConstI64ExpAstAt b n ls gl el)[2]'(by simp [gConstI64ExpAstAt])]
  exact hp.trans ((GlobalConstI64Lower.fieldsRec_single _ _ _).trans
    (GlobalConstI64Lower.funcSkip ls gl _ _ rfl))

theorem prefix_lookup (b : BitVec 64) (n : String) (C : FieldCtx) (E : ModuleEnv)
    (hE : E.globals.lookup "g_0" = none) (later : List (String × Bool × ValType)) :
    ((gConstI64ExpPrefixState b n C E).env.globals ++ later).lookup "g_0" =
      some (false, .i64) := by
  simp [gConstI64ExpPrefixState, List.lookup_append, hE]

theorem secondPass (b : BitVec 64) (n : String) (ls : ConstLocs) (gl : GReadLocs) (el : ExpLocs)
    (C : FieldCtx) (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool) (L : GC.LEnv)
    (hcfg : C.cfg = configWith fr cd) (hL : C.lanes = lanesWith L)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false)
    (hforms : C.opts.collectForms = false) (hE : E.globals.lookup "g_0" = none) :
    lowerFields C (gConstI64ExpAstAt b n ls gl el) { env := E } =
      .ok (gConstI64ExpFieldsState b n gl C E) := by
  have hp := prefixSteps b n ls gl el C E fr cd hcfg hforms
    [(gConstI64ExpAstAt b n ls gl el)[2]'(by simp [gConstI64ExpAstAt])]
  have hs : lowerFields C (gConstI64ExpAstAt b n ls gl el) { env := E } =
      lowerLocatedRec ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i64]⟩)
        (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩
        (gConstI64ExpPrefixState b n C E) C :=
    hp.trans (GlobalConstI64Lower.fieldsRec_single _ _ _)
  rw [hs, GlobalConstI64Lower.funcStep_noOwner ls gl _ C L hL hown hg hforms false
    (prefix_lookup b n C E hE _)]
  rfl

/-! ## 3. The module -/

section Module

variable (b : BitVec 64) (n : String) (ls : ConstLocs) (gl : GReadLocs) (el : ExpLocs)

theorem checkTypeNames_g :
    Lower.Check.checkTypeNames (gConstI64ExpAstAt b n ls gl el) = .ok () := by
  simp [Lower.Check.checkTypeNames, gConstI64ExpAstAt, Lower.Check.reservedTypeNames]
  with_unfolding_all rfl
theorem checkModule_g (hn : n ≠ "run") :
    Lower.Check.checkModule (gConstI64ExpAstAt b n ls gl el) = .ok () := by
  have he1 := GlobalConstExpLower.exports_nameAt "g_0" n el.val el.span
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
  simp only [gConstI64ExpAstAt, List.forIn_cons, List.forIn_nil, Lower.Check.allowedAttrs, he1,
    he2, hca1, hca2, hok, hprio]
  simp [exportRunAt, Lower.Check.reservedTypeNames, hd, pure, Except.pure, hok]
  with_unfolding_all rfl
theorem declares_g : Lower.declaresCustomDescriptors (gConstI64ExpAstAt b n ls gl el) = false := by
  with_unfolding_all rfl
theorem uses_g : Lower.Check.usesCustomDescriptors (gConstI64ExpAstAt b n ls gl el) = false := by
  with_unfolding_all rfl
theorem checkCompact_g (features : List (Silmaril.Wasm.Wax.Full.Feature × Bool)) :
    Lower.DeclaredFeatures.checkCompactImports (gConstI64ExpAstAt b n ls gl el) features =
      .ok () := by
  with_unfolding_all rfl
theorem compactOn_g (c : Bool) :
    Lower.DeclaredFeatures.compactImportsOn (gConstI64ExpAstAt b n ls gl el) c = c := by
  with_unfolding_all cases c <;> rfl
theorem checkFeatures_g (cliOff enabled : Bool) :
    Lower.Check.checkFeatures (gConstI64ExpAstAt b n ls gl el)
      (Lower.declaresCustomDescriptors (gConstI64ExpAstAt b n ls gl el)) cliOff enabled =
        .ok () := by
  simp [Lower.Check.checkFeatures, declares_g, uses_g]; rfl
theorem customOn_g (opts : Lower.ModuleOptions) :
    Lower.customDescriptorsOn (gConstI64ExpAstAt b n ls gl el) opts =
      ((opts.features.reverse.find? (·.1 == .customDescriptors)).map (·.2)).getD false := by
  simp [Lower.customDescriptorsOn, declares_g]
theorem collectEnv_g :
    Lower.collectEnv (gConstI64ExpAstAt b n ls gl el) = .ok (constI64EnvTypes, constI64Env) := by
  with_unfolding_all rfl
theorem expandSplices_g :
    Lower.expandSplices (gConstI64ExpAstAt b n ls gl el) = .ok (gConstI64ExpAstAt b n ls gl el) := by
  with_unfolding_all rfl
theorem flatten_g :
    Lower.flattenConditionals (gConstI64ExpAstAt b n ls gl el) = gConstI64ExpAstAt b n ls gl el := by
  with_unfolding_all rfl

theorem passes_g (hn : n ≠ "run") :
    Lower.lowerModuleAll (gConstI64ExpAstAt b n ls gl el) {} = (do
      let pre ← Lower.lowerFields { gConstI64ExpFieldCtxAt b n ls gl el with globalsOnly := true }
        (gConstI64ExpAstAt b n ls gl el) { env := constI64Env }
      let st ← Lower.lowerFields
        { gConstI64ExpFieldCtxAt b n ls gl el with
            allDefined := pre.defined, allGlobals := pre.env.globals }
        (gConstI64ExpAstAt b n ls gl el) { env := constI64Env }
      postPassOf (gConstI64ExpFieldCtxAt b n ls gl el).info.remap st) := by
  unfold Lower.lowerModuleAll
  have hf := fun c e => checkFeatures_g b n ls gl el c e
  rw [declares_g] at hf
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [expandSplices_g, hb, checkModule_g b n ls gl el hn, flatten_g,
    collectEnv_g, declares_g, checkCompact_g, compactOn_g, customOn_g, hf, pure_bind]
  with_unfolding_all rfl

theorem remap_t0 : (gConstI64ExpFieldCtxAt b n ls gl el).info.remap "t_0" = "t_0" := by
  simp [gConstI64ExpFieldCtxAt, Lower.Reuse.remap]
theorem remap_g0 : (gConstI64ExpFieldCtxAt b n ls gl el).info.remap "g_0" = "g_0" := by
  simp [gConstI64ExpFieldCtxAt, Lower.Reuse.remap]
theorem refs_global (s : String) : Lower.fieldTypeRefs (gConstI64ExpGlobalField n s) = [] := by
  with_unfolding_all rfl
theorem instrs_global (s : String) :
    Lower.fieldInstrs (gConstI64ExpGlobalField n s) = [.const (.i64 s)] := by
  with_unfolding_all rfl
theorem sentinel_g (s : String) :
    ((gConstI64ExpOut n s).flatMap fun f =>
        Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs).find?
      (·.startsWith "<rec-reuse:") = none := by
  simp [gConstI64ExpOut, GlobalConstI64Lower.refs_types, refs_global,
    GlobalConstI64Lower.refs_func, GlobalConstI64Lower.instrs_types, instrs_global,
    GlobalConstI64Lower.instrs_func, GlobalConstI64Lower.typeRefs_const,
    GlobalConstI64Lower.typeRefs_get]
theorem synth_g (s : String) (r : String → String) :
    Lower.synthesizedFields r [] (gConstI64ExpOut n s) = [] := by
  simp [Lower.synthesizedFields, gConstI64ExpOut, GlobalConstI64Lower.refs_types, refs_global,
    GlobalConstI64Lower.refs_func, GlobalConstI64Lower.instrs_types, instrs_global,
    GlobalConstI64Lower.instrs_func, GlobalConstI64Lower.typeRefs_const,
    GlobalConstI64Lower.typeRefs_get, GlobalConstI64Lower.foldOrder_nil]
  simp [gConstI64TypesField, gConstI64FuncField, gConstI64ExpGlobalField,
    GlobalConstI64Lower.refFuncs_get, GlobalConstI64Lower.refFuncs_const,
    GlobalConstI64Lower.foldOrder_nil]
theorem reorder_g (s : String) :
    Lower.reorderGuarded (gConstI64ExpOut n s) = gConstI64ExpOut n s := by
  with_unfolding_all rfl
theorem reorderNeeded_g (s : String) :
    Lower.reorderGuardedNeeded (gConstI64ExpOut n s) = false := by
  with_unfolding_all rfl
theorem funcField_id :
    gConstI64FuncField (gConstI64ExpFieldCtxAt b n ls gl el).info.remap = gConstI64FuncField id := by
  simp only [gConstI64FuncField, remap_t0, remap_g0, id]

theorem postPass_g (C : FieldCtx)
    (hC : C.info.remap = (gConstI64ExpFieldCtxAt b n ls gl el).info.remap) (hrun : C.run = 0) :
    postPassOf (gConstI64ExpFieldCtxAt b n ls gl el).info.remap
        (gConstI64ExpFieldsState b n gl C constI64Env) =
      .ok (gConstI64ExpLowered n (Decompile.Literal.intSpelling b),
        [.leaf 0, .leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  have hout : (gConstI64ExpFieldsState b n gl C constI64Env).out =
      gConstI64ExpOut n (Decompile.Literal.intSpelling b) := by
    simp only [gConstI64ExpFieldsState, gConstI64ExpPrefixState, hC, funcField_id,
      gConstI64ExpOut, List.cons_append, List.nil_append]
  unfold postPassOf
  simp only [hout, sentinel_g, Bool.not_false, synth_g, List.append_nil, reorder_g,
    reorderNeeded_g, List.map_nil]
  simp only [gConstI64ExpFieldsState, gConstI64ExpPrefixState,
    GlobalConstI64Lower.instrItems_get gl, hrun]
  simp [gConstI64ExpOut, gConstI64ExpLowered, gConstI64TypesField, gConstI64FuncField,
    gConstI64ExpGlobalField, pure, Except.pure]

theorem lowerModuleAll_g (hn : n ≠ "run") :
    Lower.lowerModuleAll (gConstI64ExpAstAt b n ls gl el) {} =
      .ok (gConstI64ExpLowered n (Decompile.Literal.intSpelling b),
        [.leaf 0, .leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  rw [passes_g b n ls gl el hn,
    firstPass b n ls gl el (gConstI64ExpFieldCtxAt b n ls gl el) constI64Env _ false rfl rfl]
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [hb, secondPass b n ls gl el _ constI64Env _ false _ rfl rfl rfl rfl rfl rfl, hb]
  exact postPass_g b n ls gl el _ rfl rfl

theorem lowerModule_g (hn : n ≠ "run") :
    Lower.lowerModule (gConstI64ExpAstAt b n ls gl el) =
      .ok (gConstI64ExpLowered n (Decompile.Literal.intSpelling b)) := by
  unfold Lower.lowerModule Lower.lowerModuleProv
  rw [lowerModuleAll_g b n ls gl el hn]
  rfl

end Module

/-! ## 4. Resolve and the Core projection -/

theorem resolveToCore_gConstI64ExpLowered (n s : String) (v : Nat)
    (h : Resolve.intBits 64 s = .ok v) :
    resolveToCore (gConstI64ExpLowered n s) = .ok (gConstI64Exp v.toUInt64.toBitVec (some n)) := by
  have hc : Resolve.const (.i64 s) = .ok (.i64 v.toUInt64) := by
    simp [Resolve.const, h, bind, Except.bind, pure, Except.pure]
  have hp : ∀ env ls,
      Resolve.plain env ls (.const (.i64 s)) = .ok (.const (.i64 v.toUInt64)) := by
    intro env ls; simp only [Resolve.plain, hc]; rfl
  have hi : ∀ env ls,
      Resolve.instrs env ls [.const (.i64 s)] = pure [.const (.i64 v.toUInt64)] := by
    intro env ls; simp only [Resolve.instrs, Resolve.instr, hp]; rfl
  have hce : ∀ env,
      Resolve.constExpr env [.const (.i64 s)] = pure [.const (.i64 v.toUInt64)] := by
    intro env; simp only [Resolve.constExpr, hi]; rfl
  have he : SugarExpand.expandChecked (gConstI64ExpLowered n s) = .ok (gConstI64ExpLowered n s) := by
    with_unfolding_all rfl
  have hprep : Resolve.prepared {} (gConstI64ExpLowered n s) = gConstI64ExpLowered n s := by
    with_unfolding_all rfl
  unfold resolveToCore Resolve.module_
  simp only [he, hprep, bind, Except.bind]
  simp only [gConstI64ExpLowered, List.filterMap, List.zipIdx, List.forIn_cons, List.forIn_nil,
    List.mapM_cons, List.mapM_nil, hce]
  with_unfolding_all rfl

theorem resolveToCore_intSpelling (b : BitVec 64) (n : String) :
    resolveToCore (gConstI64ExpLowered n (Decompile.Literal.intSpelling b)) =
      .ok (gConstI64Exp b (some n)) := by
  rw [resolveToCore_gConstI64ExpLowered _ _ _
    (Decompile.Literal.intBits_intSpelling (by decide) b), toUInt64_toNat_toBitVec]

theorem compileCore_located (b : BitVec 64) (n : String) (ls : ConstLocs) (gl : GReadLocs)
    (el : ExpLocs) (hn : n ≠ "run") :
    Decompile.RoundTrip.compileCore (gConstI64ExpAstAt b n ls gl el) =
      .ok (gConstI64Exp b (some n)) := by
  rw [compileCore_eq, lowerModule_g b n ls gl el hn]
  exact resolveToCore_intSpelling b n

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpLower
