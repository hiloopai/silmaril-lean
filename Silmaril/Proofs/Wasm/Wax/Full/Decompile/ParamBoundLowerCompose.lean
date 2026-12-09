module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerCompose.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerDriver
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.FuncOwner.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwResolve
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Thms

@[expose] public section

/-! # Proofs: the conditional lowering driver on the two-parameter `run` module

* **Environment and passes** (`collectEnv_boundExact`, `lowerModuleAll_bound_passes`,
  `lowerFields_globals_boundExact`): production computes `boundEnv t` and `boundFieldCtx t ws`.
  The globals-only pass emits only the type field.
* **Second pass** (`lowerFields_second_bound`): production `FuncOwner.funcStep` on
  `boundField t ws`.
* **Layer A** (`lowerFuncWith_of_bodyCode`): production `lowerFuncWith` on the `run` signature,
  from the typed-body map result, starting from the real `Fragment.lowerEntry` and with the final
  allocation free.
* **Post-pass** (`refs_out`, `synth_out`, `reorder_out`): under `hrefs`, `hls` and `hfun`, the
  rec-reuse sentinel finds nothing, `synthesizedFields` is empty, and `reorderGuarded` is the
  identity.
* **Driver** (`lowerModule_boundModuleAst_of`) and its **Pw instance** (`lowerModule_pw_of`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerComposeP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PwResolveP (preorder_pw mem_pw filterMap_pw)

theorem collectEnv_boundExact (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    Lower.collectEnv (boundModuleAst t ws) = .ok (boundEnvTypes t, boundEnv t) := by
  rw [collectEnv_bound]
  cases t <;> simp only [boundModuleAst, typeName_zero, funcName_zero, localName_zero',
    localName_one', treeSign, boundEnv, boundEnvTypes, boundTypeT0] <;> with_unfolding_all rfl

theorem lowerModuleAll_bound_passes (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    Lower.lowerModuleAll (boundModuleAst t ws) {} = (do
      let pre ← Lower.lowerFields { boundFieldCtx t ws with globalsOnly := true }
        (boundModuleAst t ws)
        { env := boundEnv t }
      let st ← Lower.lowerFields
        { boundFieldCtx t ws with allDefined := pre.defined, allGlobals := pre.env.globals }
        (boundModuleAst t ws) { env := boundEnv t }
      postPassOf (boundFieldCtx t ws).info.remap st) := by
  unfold Lower.lowerModuleAll
  have hf := fun c e => checkFeatures_bound t ws c e
  rw [declaresCustomDescriptors_bound] at hf
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  have hfa : Lower.featureAnnotations (boundModuleAst t ws) = .ok [] := by
    rw [featureAnnotations_bound]; cases t <;> with_unfolding_all rfl
  simp only [expandSplices_bound, hb, checkModule_bound, flattenConditionals_bound,
    collectEnv_boundExact, declaresCustomDescriptors_bound, checkCompactImports_bound,
    compactImportsOn_bound, hf, pure_bind]
  with_unfolding_all rfl

theorem lowerFields_globals_boundExact (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    Lower.lowerFields { boundFieldCtx t ws with globalsOnly := true } (boundModuleAst t ws)
      { env := boundEnv t } =
      .ok { env := boundEnv t, out := [boundTypesField t (boundFieldCtx t ws).info.remap],
            prov := [.leaf 0] } := by
  rw [lowerFields_globals_bound]
  cases t <;> simp only [boundModuleAst, typeName_zero, funcName_zero, localName_zero',
    localName_one'] <;> with_unfolding_all rfl

/-- The type field of `boundModuleAst t ws`. -/
private def boundTypeSrc (t : Silmaril.Wasm.IntType) : Located (ModuleField Loc) :=
  (boundModuleAst t []).head (by simp [boundModuleAst])

private theorem boundModuleAst_split (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    boundModuleAst t ws = [boundTypeSrc t, boundField t ws] := rfl

theorem lowerFields_second_bound (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    Lower.lowerFields { boundFieldCtx t ws with allDefined := [], allGlobals := [] }
        (boundModuleAst t ws) { env := boundEnv t } =
      Lower.FuncOwner.funcStep (boundField t ws) (Convert.ident (Convert.funcName 0))
        (some (Convert.ident (Convert.typeName 0))) (some (treeSign t)) none ws
        [Convert.stringAttr "export" "run"]
        { env := boundEnv t, out := [boundTypesField t (boundFieldCtx t ws).info.remap],
          prov := [.leaf 0] }
        { boundFieldCtx t ws with allDefined := [], allGlobals := [] } [] (fun _ _ => none) := by
  rw [boundModuleAst_split]
  simp only [Lower.lowerFields, Lower.lowerFieldsRec, bind_pure]
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  have htype : Lower.lowerLocatedRec (boundTypeSrc t) { env := boundEnv t }
      { boundFieldCtx t ws with allDefined := [], allGlobals := [] } =
      .ok { env := boundEnv t, out := [boundTypesField t (boundFieldCtx t ws).info.remap],
            prov := [.leaf 0] } := by
    cases t <;> simp only [boundTypeSrc, boundModuleAst, typeName_zero, funcName_zero,
      localName_zero', localName_one'] <;> with_unfolding_all rfl
  rw [htype, hb, boundField, Convert.L, Located.noLoc, Lower.lowerLocatedRec]
  exact Lower.FuncOwner.lowerField_func_noOwner _ _ _ _ _ _ _ _ _ _ rfl rfl

theorem t0_notRec : ("t_0".startsWith "<rec-reuse:") = false := by
  rw [String.startsWith_string_eq_false_iff]; simp

theorem t0_notFunc : ("t_0".startsWith "<func:") = false := by
  rw [String.startsWith_string_eq_false_iff]; simp

/-- The driver's `remap` keeps `t_0`: it rewrites only `<func:…>` names. -/
theorem remap_t0 (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    (boundFieldCtx t ws).info.remap "t_0" = "t_0" := by
  unfold boundFieldCtx
  simp [Lower.Reuse.remap, t0_notFunc]

theorem funcSigOf_bound (t : Silmaril.Wasm.IntType) : Lower.funcSigOf (boundEnv t).types
    (some (Convert.ident (Convert.typeName 0))) (some (treeSign t)) = .ok (treeSign t) := by
  cases t <;> simp only [typeName_zero] <;> with_unfolding_all rfl

/-- **Layer A (generic):** production `lowerFuncWith` on the shared `run` signature, from the exact
typed-body map result with the real initial state `lowerEntry none (treeSign t).params`. The body
`typed`, its code `cs` and the final state `st` are arbitrary, so the allocation may vary. -/
theorem lowerFuncWith_of_bodyCode (L : GC.LEnv) (t : Silmaril.Wasm.IntType)
    (typed : List TypedInstr) (store : Elab.Store) (info : TypeInfo)
    (cs : List (List Target.TInstr)) (st : LState)
    (hex : Lower.exports (Convert.ident (Convert.funcName 0)).desc
      [Convert.stringAttr "export" "run"] = .ok ["run"])
    (hpri : Lower.compilationPriority [Convert.stringAttr "export" "run"] = none)
    (hcode : ((typed.mapM (Lower.lowerWith (Lower.lanesWith L))).run ⟨store, info⟩).run
      (Fragment.lowerEntry none (treeSign t).params) = .ok (cs, st)) :
    Lower.lowerFuncWith (Lower.lanesWith L) ⟨store, info⟩
      (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
      (some (treeSign t)) typed [Convert.stringAttr "export" "run"] none =
      .ok (.func (some (Convert.ident (Convert.funcName 0)).desc)
        (some (Lower.index info.remap (Convert.ident (Convert.typeName 0))),
          some (Lower.funcType info.remap (treeSign t)))
        st.allocated.reverse cs.flatten ["run"] none) := by
  show (do
      let (code, st') ←
        ((typed.mapM (Lower.lowerWith (Lower.lanesWith L))).run ⟨store, info⟩).run
        (Fragment.lowerEntry none (treeSign t).params)
      let tu : Target.TTypeUse :=
        (some (Lower.index info.remap (Convert.ident (Convert.typeName 0))),
        some (Lower.funcType info.remap (treeSign t)))
      return Target.Text.ModuleField.func (some (Convert.ident (Convert.funcName 0)).desc) tu
        st'.allocated.reverse code.flatten
        (← Lower.exports (Convert.ident (Convert.funcName 0)).desc
          [Convert.stringAttr "export" "run"])
        (Lower.compilationPriority [Convert.stringAttr "export" "run"])) = _
  rw [hcode]
  simp [bind, Except.bind, pure, Except.pure, hex, hpri]

/-! ## Post-pass on the actual output and the final assembly -/

theorem refs_out (t : Silmaril.Wasm.IntType) (remap : String → String) (ls)
    (code : List Target.TInstr)
    (hremap : remap "t_0" = "t_0")
    (hrefs : ∀ i ∈ Target.preorderList code, Lower.typeRefs i = [])
    (hls : ∀ l ∈ ls, Lower.valRef l.2 = []) :
    Lower.fieldTypeRefs (boundFuncOut t remap ls code) ++
      (Lower.fieldInstrs (boundFuncOut t remap ls code)).flatMap Lower.typeRefs = ["t_0"] := by
  have h1 : ls.flatMap (Lower.valRef ·.2) = [] := by rw [List.flatMap_eq_nil_iff]; exact hls
  have h2 : (Target.preorderList code).flatMap Lower.typeRefs = [] := by
    rw [List.flatMap_eq_nil_iff]; exact hrefs
  have hf : Lower.fieldInstrs (boundFuncOut t remap ls code) = Target.preorderList code := by
    simp [Lower.fieldInstrs, Lower.fieldInstrsRev, Lower.fieldInstrsLeaf, boundFuncOut]
  rw [hf, h2]
  cases t <;> simp [Lower.fieldTypeRefs, Lower.fieldTypeRefsRev, Lower.fieldTypeRefsLeaf,
    boundFuncOut,
    typeName_zero, Lower.index, Lower.funcType, treeSign, h1] <;>
    exact ⟨hremap, rfl, rfl, rfl⟩

theorem synth_out (t : Silmaril.Wasm.IntType) (remap : String → String) (ls)
    (code : List Target.TInstr)
    (rt : Target.RecType Target.TIdx String) (hremap : remap "t_0" = "t_0")
    (hrefs : ∀ i ∈ Target.preorderList code, Lower.typeRefs i = [])
    (hls : ∀ l ∈ ls, Lower.valRef l.2 = [])
    (hfun : Lower.refFuncs (Target.preorderList code) = []) :
    Lower.synthesizedFields remap [] [.types rt, boundFuncOut t remap ls code] true = [] := by
  have hr := refs_out t remap ls code hremap hrefs hls
  have hty : Lower.fieldTypeRefs (.types rt) ++
      (Lower.fieldInstrs (.types rt)).flatMap Lower.typeRefs = [] := by
    simp [Lower.fieldTypeRefs, Lower.fieldTypeRefsRev, Lower.fieldTypeRefsLeaf, Lower.fieldInstrs,
      Lower.fieldInstrsRev, Lower.fieldInstrsLeaf]
  have hfl : Array.foldl (fun (acc : List String) bucket => bucket.reverse ++ acc) []
      (Array.replicate 16 ([] : List String)) 0 16 = [] := by with_unfolding_all rfl
  have hb : Lower.HashOrder.buckets [] = Array.replicate 16 [] := by with_unfolding_all rfl
  simp only [Lower.synthesizedFields, List.flatMap_cons, List.flatMap_nil, List.append_nil, hr, hty,
    List.nil_append]
  simp [boundFuncOut, hfun, Lower.HashOrder.foldOrder, hb, hfl]

theorem reorder_out (t : Silmaril.Wasm.IntType) (remap : String → String) (ls)
    (code : List Target.TInstr)
    (rt : Target.RecType Target.TIdx String) :
    Lower.reorderGuarded [.types rt, boundFuncOut t remap ls code] =
      [.types rt, boundFuncOut t remap ls code] := by
  have : Lower.reorderGuardedNeeded [.types rt, boundFuncOut t remap ls code] = false := by
    with_unfolding_all rfl
  simp [Lower.reorderGuarded, this]

theorem boundTypesField_types (t : Silmaril.Wasm.IntType) (remap : String → String) :
    ∃ rt, boundTypesField t remap = .types rt := by
  unfold boundTypesField
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The driver's lanes are the registered lanes over `boundL t` (definitional). -/
theorem lanes_bound (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    (boundFieldCtx t ws).lanes = Lower.lanesWith (boundL t) := rfl

theorem hex_run : Lower.exports (Convert.ident (Convert.funcName 0)).desc
    [Convert.stringAttr "export" "run"] = .ok ["run"] := by with_unfolding_all rfl
theorem hpri_run : Lower.compilationPriority [Convert.stringAttr "export" "run"] = none := by
  with_unfolding_all rfl

theorem lowerModule_boundModuleAst_of (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc))
    (typed : List TypedInstr) (store : Elab.Store) (cs : List (List Target.TInstr)) (st : LState)
    (hel : Elab.run { boundEnv t with globals := [] }
      (Elab.elabFuncWith (boundFieldCtx t ws).cfg ((treeSign t).params.map (·.desc))
        (treeSign t).results ws Loc.dummy none) = .ok (typed, store))
    (hcode : ((typed.mapM (Lower.lowerWith (boundFieldCtx t ws).lanes)).run
      ⟨store, { (boundFieldCtx t ws).info with sideRemap := fun _ _ => none }⟩).run
      (Fragment.lowerEntry none (treeSign t).params) = .ok (cs, st))
    (hrefs : ∀ i ∈ Target.preorderList cs.flatten, Lower.typeRefs i = [])
    (hls : ∀ l ∈ st.allocated.reverse, Lower.valRef l.2 = [])
    (hfun : Lower.refFuncs (Target.preorderList cs.flatten) = []) :
    Lower.lowerModule (boundModuleAst t ws) =
      .ok { name := none, fields := [boundTypesField t (boundFieldCtx t ws).info.remap,
        boundFuncOut t (boundFieldCtx t ws).info.remap st.allocated.reverse cs.flatten] } := by
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  have hA := lowerFuncWith_of_bodyCode (boundL t) t typed store
    { (boundFieldCtx t ws).info with sideRemap := fun _ _ => none } cs st hex_run hpri_run
    (by rw [← lanes_bound t ws]; exact hcode)
  unfold Lower.lowerModule Lower.lowerModuleProv
  rw [lowerModuleAll_bound_passes, lowerFields_globals_boundExact, hb]
  erw [lowerFields_second_bound]
  simp only [Lower.FuncOwner.funcStep, funcSigOf_bound, hb]
  have hloc : (boundField t ws).loc = Loc.dummy := rfl
  have hel' : liftDiag (Elab.run { boundEnv t with globals := [] }
      (Elab.elabFuncWith (boundFieldCtx t ws).cfg ((treeSign t).params.map (·.desc))
        (treeSign t).results ws (boundField t ws).loc)) = .ok (typed, store) := by
    rw [hloc, hel]; rfl
  let inf : TypeInfo := { (boundFieldCtx t ws).info with sideRemap := fun _ _ => none }
  have hA' : lowerFuncWith (boundFieldCtx t ws).lanes ⟨store, inf⟩
      (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
      (some (treeSign t)) typed [Convert.stringAttr "export" "run"] =
      .ok (boundFuncOut t (boundFieldCtx t ws).info.remap st.allocated.reverse cs.flatten) := hA
  have hg : guardedExportFields Target.ExternKind.func (Convert.ident (Convert.funcName 0)).desc
      [Convert.stringAttr "export" "run"] = .ok [] := by
    rw [show (Convert.ident (Convert.funcName 0)).desc = "f_0" by
      simp [Convert.ident, funcName_zero]; rfl]
    exact guardedExportFields_exportRun
  have hs : startFields (Convert.ident (Convert.funcName 0)).desc
      [Convert.stringAttr "export" "run"] = [] := by
    rw [show (Convert.ident (Convert.funcName 0)).desc = "f_0" by
      simp [Convert.ident, funcName_zero]; rfl]
    exact startFields_exportRun
  erw [hel']
  simp only [hb]
  erw [hA']
  simp only [hb, hg, hs, List.append_nil, List.cons_append, List.nil_append,
    pure_bind]
  obtain ⟨rt, hrt⟩ := boundTypesField_types t (boundFieldCtx t ws).info.remap
  rw [hrt]
  have hremap := remap_t0 t ws
  have hr := refs_out t (boundFieldCtx t ws).info.remap st.allocated.reverse cs.flatten hremap
    hrefs hls
  have hty : Lower.fieldTypeRefs (.types rt) ++
      (Lower.fieldInstrs (.types rt)).flatMap Lower.typeRefs = [] := by
    simp [Lower.fieldTypeRefs, Lower.fieldTypeRefsRev, Lower.fieldTypeRefsLeaf, Lower.fieldInstrs,
      Lower.fieldInstrsRev, Lower.fieldInstrsLeaf]
  have hsy := synth_out t (boundFieldCtx t ws).info.remap st.allocated.reverse cs.flatten rt
    hremap hrefs
    hls hfun
  have hro := reorder_out t (boundFieldCtx t ws).info.remap st.allocated.reverse cs.flatten rt
  simp only [postPassOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, hty, hr,
    List.nil_append, Bool.not_false]
  have hfind : List.find? (fun x => x.startsWith "<rec-reuse:") ["t_0"] = none := by
    simp [List.find?, t0_notRec]
  rw [hfind]
  simp only [hsy, List.append_nil, hro]
  rfl

/-! ## Instantiation: the parameter-write subprofile -/


theorem hrefs_pw (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ∀ i ∈ Target.preorderList (pwTcode t ws e), Lower.typeRefs i = [] := by
  rw [preorder_pw]
  intro i hi
  rcases mem_pw t ws e i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨x, rfl⟩ <;> rfl

theorem hfun_pw (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    Lower.refFuncs (Target.preorderList (pwTcode t ws e)) = [] := by
  unfold Lower.refFuncs
  rw [preorder_pw, filterMap_pw t ws e _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]

theorem out_pw (t : Silmaril.Wasm.IntType) (remap : String → String)
    (hremap : remap "t_0" = "t_0")
    (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ({ name := none,
        fields := [boundTypesField t remap, boundFuncOut t remap [] (pwTcode t ws e)] } :
      Target.Text.Module) = pwLowered t ws e := by
  cases t <;> simp [boundTypesField, boundFuncOut, pwLowered, Lower.recType, Lower.index,
    Lower.funcType, treeSign, typeName_zero, funcName_zero, localName_zero', localName_one'] <;>
    refine ⟨?_, rfl, hremap, ?_⟩ <;>
    first
    | with_unfolding_all rfl
    | simp [Convert.L, Located.noLoc, Lower.valType, tval, Convert.numType, Convert.ident]

/-- **Pw instantiation of the conditional driver.** For the parameter-write subprofile, given the
elaboration witness `hel` and the typed-body lowering result `hcode` (both premises; neither is
solved here), together with the body-lowering postconditions `hc` (the code is `pwTcode`) and
`hst` (no allocated locals), production `Lower.lowerModule` on the decompiled AST returns exactly
the explicit lowered target `pwLowered t ws e`. This is `Task.lowerPw`'s conclusion at the AST
itself, without the relocation quantifier. -/
theorem lowerModule_pw_of (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (typed : List TypedInstr) (store : Elab.Store) (cs : List (List Target.TInstr)) (st : LState)
    (hel : Elab.run { boundEnv t with globals := [] }
      (Elab.elabFuncWith (boundFieldCtx t ((pwStmts ws e).map fun s => (s.toB).wax t)).cfg
        ((treeSign t).params.map (·.desc)) (treeSign t).results
        ((pwStmts ws e).map fun s => (s.toB).wax t) Loc.dummy none) = .ok (typed, store))
    (hcode : ((typed.mapM (Lower.lowerWith
        (boundFieldCtx t ((pwStmts ws e).map fun s => (s.toB).wax t)).lanes)).run
      ⟨store, { (boundFieldCtx t ((pwStmts ws e).map fun s => (s.toB).wax t)).info with
        sideRemap := fun _ _ => none }⟩).run
      (Fragment.lowerEntry none (treeSign t).params) = .ok (cs, st))
    (hc : cs.flatten = pwTcode t ws e) (hst : st.allocated = []) :
    Lower.lowerModule (xtreesAstL [("run", pwFn t ws e)]) = .ok (pwLowered t ws e) := by
  rw [ast_pw]
  have h := lowerModule_boundModuleAst_of t _ typed store cs st hel hcode
    (by rw [hc]; exact hrefs_pw t ws e) (by rw [hst]; simp) (by rw [hc]; exact hfun_pw t ws e)
  rw [h, hc, hst]
  exact congrArg Except.ok (out_pw t _ (remap_t0 t _) ws e)


end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerComposeP
