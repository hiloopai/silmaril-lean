module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Outcomes
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Complete

@[expose] public section

/-! # Proofs: `apply` then specialization is `-D`

Proofs of the bridge theorems of `Silmaril.Wasm.Wax.Full.Conditions.Thms`. One
`Instr.rec` induction (fourteen motives) relates each `Preprocess` walk (`specInstr`,
`specOne`, `specBody`, …) on a syntax node to the same walk on the node rewritten by
`mapModuleM`, given that the evaluator (`specEval`) cannot tell each condition from its
rewriting; one `ModuleField.rec` induction does the same for fields, where the positions
specialization does not walk must hold no condition (`occUnwalkedModule`). The bridge
instantiates the rewriting with `apply`'s constants, using whole-condition agreement
(`Complete.evalCondM_agrees`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.Bridge

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions
open Silmaril.Proofs.Wasm.Wax.Full.Conditions.Outcomes (G)

/-! ## Rewriting where there is no condition changes nothing -/

section
variable (g : Cond → Cond)

theorem instr_id (y : Instr Loc) : occInstr y = [] → mapInstrM (M := Id) (G g) y = pure y := by
  apply Instr.rec
    (motive_1 := fun d => occDesc d = [] → mapDescM (M := Id) (G g) d = pure d)
    (motive_2 := fun y => occInstr y = [] → mapInstrM (M := Id) (G g) y = pure y)
    (motive_3 := fun a => occArm a = [] → mapArmM (M := Id) (G g) a = pure a)
    (motive_4 := fun b => occBlock b = [] → mapBlockM (M := Id) (G g) b = pure b)
    (motive_5 := fun o => occOptInstr o = [] → mapOptInstrM (M := Id) (G g) o = pure o)
    (motive_6 := fun o => occOptBlock o = [] → mapOptBlockM (M := Id) (G g) o = pure o)
    (motive_7 := fun bs => occNamedBlocks bs = [] → mapNamedBlocksM (M := Id) (G g) bs = pure bs)
    (motive_8 := fun as => occArms as = [] → mapArmsM (M := Id) (G g) as = pure as)
    (motive_9 := fun is => occInstrs is = [] → mapInstrsM (M := Id) (G g) is = pure is)
    (motive_10 := fun fs => occInits fs = [] → mapInitsM (M := Id) (G g) fs = pure fs)
    (motive_11 := fun as => occMatchArms as = [] → mapMatchArmsM (M := Id) (G g) as = pure as)
    (motive_12 := fun p => occBlock p.2 = [] → mapBlockM (M := Id) (G g) p.2 = pure p.2)
    (motive_13 := fun p => occOptInstr p.2 = [] → mapOptInstrM (M := Id) (G g) p.2 = pure p.2)
    (motive_14 := fun p => occBlock p.2 = [] → mapBlockM (M := Id) (G g) p.2 = pure p.2)
  all_goals intros
  all_goals
    simp_all [mapInstrM, mapDescM, mapArmM, mapBlockM, mapOptInstrM, mapOptBlockM,
      mapNamedBlocksM, mapArmsM, mapInstrsM, mapInitsM, mapMatchArmsM,
      occInstr, occDesc, occArm, occBlock, occOptInstr, occOptBlock, occNamedBlocks, occArms,
      occInstrs, occInits, occMatchArms]

end

/-! ## `-D` specialization commutes with a rewriting that the evaluator cannot tell apart -/

/-- The evaluator gives the same result (and diagnostics) on `c` under `env` as on `g c`
under `env'`, for every condition of `l`. -/
def Agree (env env' : List (String × CondValue)) (g : Cond → Cond) (l : List Cond) : Prop :=
  ∀ c ∈ l, specEval env c = specEval env' (g c)

theorem id_map {α β : Type} (f : α → β) (x : Id α) : (f <$> x : Id β) = f (Id.run x) := rfl
theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f (Id.run x) := rfl
theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

section
variable (env env' : List (String × CondValue)) (g : Cond → Cond)

theorem agree_append {a b : List Cond} : Agree env env' g (a ++ b) ↔ Agree env env' g a ∧ Agree env env' g b := by
  simp only [Agree, List.mem_append, or_imp, forall_and]

theorem agree_cons {c : Cond} {l : List Cond} :
    Agree env env' g (c :: l) ↔ specEval env c = specEval env' (g c) ∧ Agree env env' g l := by
  simp [Agree]

theorem spec_instr (y : Instr Loc) : Agree env env' g (occInstr y) →
    specInstr env y = specInstr env' (mapInstrM (M := Id) (G g) y) ∧
    specOne env y = specOne env' (mapInstrM (M := Id) (G g) y) := by
  apply Instr.rec
    (motive_1 := fun d => Agree env env' g (occDesc d) →
      specDesc env d = specDesc env' (mapDescM (M := Id) (G g) d) ∧
      ∀ info hints, specInstr env (.mk d info hints) =
          specInstr env' (.mk (mapDescM (M := Id) (G g) d) info hints) ∧
        specOne env (.mk d info hints) = specOne env' (.mk (mapDescM (M := Id) (G g) d) info hints))
    (motive_2 := fun y => Agree env env' g (occInstr y) →
      specInstr env y = specInstr env' (mapInstrM (M := Id) (G g) y) ∧
      specOne env y = specOne env' (mapInstrM (M := Id) (G g) y))
    (motive_3 := fun a => Agree env env' g (occArm a) → ∀ rest rest',
      specArms env rest = specArms env' rest' →
      specArms env (a :: rest) = specArms env' (mapArmM (M := Id) (G g) a :: rest'))
    (motive_4 := fun b => Agree env env' g (occBlock b) →
      specBody env b = specBody env' (mapBlockM (M := Id) (G g) b) ∧
      specBodyInstrs env b = specBodyInstrs env' (mapBlockM (M := Id) (G g) b))
    (motive_5 := fun o => Agree env env' g (occOptInstr o) →
      specOneOpt env o = specOneOpt env' (mapOptInstrM (M := Id) (G g) o))
    (motive_6 := fun o => Agree env env' g (occOptBlock o) →
      specBodyOpt env o = specBodyOpt env' (mapOptBlockM (M := Id) (G g) o) ∧
      (match o with | some e => specBodyInstrs env e | none => pure []) =
        (match mapOptBlockM (M := Id) (G g) o with
          | some e => specBodyInstrs env' e | none => pure []))
    (motive_7 := fun bs => Agree env env' g (occNamedBlocks bs) →
      specLabelledBodies env bs = specLabelledBodies env' (mapNamedBlocksM (M := Id) (G g) bs))
    (motive_8 := fun as => Agree env env' g (occArms as) →
      specArms env as = specArms env' (mapArmsM (M := Id) (G g) as))
    (motive_9 := fun is => Agree env env' g (occInstrs is) →
      specInstrs env is = specInstrs env' (mapInstrsM (M := Id) (G g) is) ∧
      specOnes env is = specOnes env' (mapInstrsM (M := Id) (G g) is))
    (motive_10 := fun fs => Agree env env' g (occInits fs) →
      specStructFields env fs = specStructFields env' (mapInitsM (M := Id) (G g) fs))
    (motive_11 := fun as => Agree env env' g (occMatchArms as) →
      specMatchArms env as = specMatchArms env' (mapMatchArmsM (M := Id) (G g) as))
    (motive_12 := fun p => Agree env env' g (occBlock p.2) →
      specBody env p.2 = specBody env' (mapBlockM (M := Id) (G g) p.2))
    (motive_13 := fun p => Agree env env' g (occOptInstr p.2) →
      specOneOpt env p.2 = specOneOpt env' (mapOptInstrM (M := Id) (G g) p.2))
    (motive_14 := fun p => Agree env env' g (occBlock p.2) →
      specBody env p.2 = specBody env' (mapBlockM (M := Id) (G g) p.2))
  case ifAnnotation =>
    intro c t e iht ihe h
    have hc : specEval env c = specEval env' (g c) := h c (by simp [occDesc])
    have ht : Agree env env' g (occBlock t) := fun x hx => h x (by simp [occDesc, hx])
    have he : Agree env env' g (occOptBlock e) := fun x hx => h x (by simp [occDesc, hx])
    obtain ⟨ht1, ht2⟩ := iht ht
    obtain ⟨he1, he2⟩ := ihe he
    refine ⟨?_, fun info hints => ⟨?_, ?_⟩⟩
    · simp only [mapDescM, specDesc, id_bind, id_pure, Id.run]
    · rw [specInstr.eq_def, specInstr.eq_def]
      simp only [hc, ht2, he1]
      congr 1
      funext r
      cases r <;> first | exact he2 | exact ht2 | simp only [ht1]
    · simp only [mapDescM, specOne, id_bind, id_pure, Id.run]
  all_goals intros
  all_goals try (rename_i ihd itl h
                 exact ihd ((agree_append env env' g).1 h).1 _ _ (itl ((agree_append env env' g).1 h).2))
  all_goals
    simp_all [mapInstrM, mapDescM, mapArmM, mapBlockM, mapOptInstrM, mapOptBlockM,
      mapNamedBlocksM, mapArmsM, mapInstrsM, mapInitsM, mapMatchArmsM,
      occInstr, occDesc, occArm, occBlock, occOptInstr, occOptBlock, occNamedBlocks, occArms,
      occInstrs, occInits, occMatchArms, agree_append,
      specInstr, specOne, specDesc, specBody, specBodyInstrs, specBodyOpt, specOneOpt,
      specInstrs, specOnes, specLabelledBodies, specArms, specStructFields, specMatchArms,
      id_bind, id_pure, Id.run]

end

/-! ## Lists, attributes, segments -/

section
variable (g : Cond → Cond)

theorem instrs_id (is : List (Instr Loc)) (h : occInstrs is = []) :
    mapInstrsM (M := Id) (G g) is = pure is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [occInstrs, List.append_eq_nil_iff] at h
    simp [mapInstrsM, instr_id g i h.1, ih h.2, id_bind, id_pure, Id.run]

theorem optInstr_id (o : Option (Instr Loc)) (h : occOptInstr o = []) :
    mapOptInstrM (M := Id) (G g) o = pure o := by
  cases o with
  | none => rfl
  | some i => simp [mapOptInstrM, instr_id g i h, id_bind, id_pure, Id.run]

theorem memData_id (ds : List (MemData Loc)) (h : occMemData ds = []) :
    mapMemDataM (M := Id) (G g) ds = pure ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [occMemData, List.flatMap_cons, List.append_eq_nil_iff] at h ih
    simp [mapMemDataM, instr_id g _ h.1, ih h.2, id_bind, id_pure, Id.run]

theorem dataMode_id (md : DataMode Loc) (h : occDataMode md = []) :
    mapDataModeM (M := Id) (G g) md = pure md := by
  cases md with
  | passive => rfl
  | active x o => simp [mapDataModeM, instr_id g o h, id_bind, id_pure, Id.run]

theorem elemMode_id (md : ElemMode Loc) (h : occElemMode md = []) :
    mapElemModeM (M := Id) (G g) md = pure md := by
  cases md with
  | passive => rfl
  | active x o => simp [mapElemModeM, instr_id g o h, id_bind, id_pure, Id.run]

theorem attrs_id (as : List Attribute) (h : occAttrs as = []) :
    mapAttrsM (M := Id) (G g) as = pure as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [occAttrs, List.flatMap_cons, List.append_eq_nil_iff] at h ih
    obtain ⟨n, v, gd, sp⟩ := a
    simp only [occAttr, List.append_eq_nil_iff] at h
    cases gd with
    | none => simp_all [mapAttrsM, mapAttrM, optInstr_id g v h.1.1, id_bind, id_pure, Id.run]
    | some c => simp at h

end

section
variable (env env' : List (String × CondValue)) (g : Cond → Cond)

theorem spec_instrs (is : List (Instr Loc)) (h : Agree env env' g (occInstrs is)) :
    specInstrs env is = specInstrs env' (mapInstrsM (M := Id) (G g) is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [occInstrs, agree_append] at h
    simp [specInstrs, mapInstrsM, (spec_instr env env' g i h.1).1, ih h.2, id_bind, id_pure,
      Id.run]

theorem spec_one (i : Instr Loc) (h : Agree env env' g (occInstr i)) :
    specOne env i = specOne env' (mapInstrM (M := Id) (G g) i) :=
  (spec_instr env env' g i h).2

theorem specAttrs_noGuards (as : List Attribute) (h : occAttrGuards as = []) :
    specAttrs env as = pure as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [occAttrGuards, List.flatMap_cons, List.append_eq_nil_iff] at h ih
    obtain ⟨n, v, gd, sp⟩ := a
    cases gd with
    | none => simp [specAttrs, ih h.2]
    | some c => simp at h

theorem spec_attrs (as : List Attribute) (h : Agree env env' g (occAttrs as))
    (hv : occAttrValues as = []) : specAttrs env as = specAttrs env' (mapAttrsM (M := Id) (G g) as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [occAttrs, List.flatMap_cons, agree_append] at h
    simp only [occAttrValues, List.flatMap_cons, List.append_eq_nil_iff] at hv
    have ih' := ih h.2 hv.2
    obtain ⟨n, v, gd, sp⟩ := a
    simp only [occAttr] at h hv
    cases gd with
    | none =>
      simp [specAttrs, mapAttrsM, mapAttrM, optInstr_id g v hv.1, ih', id_bind, id_pure, Id.run]
    | some c =>
      have hc : specEval env c.desc = specEval env' (g c.desc) := h.1 c.desc (by simp)
      simp [specAttrs, mapAttrsM, mapAttrM, optInstr_id g v hv.1, ih', id_bind, id_pure, id_map, Id.run, hc]

theorem spec_decl (d : Located ImportDecl) (h : Agree env env' g (occDecl d))
    (hv : occAttrValues d.desc.attributes = []) :
    specDecl env d = specDecl env' (mapDeclM (M := Id) (G g) d) := by
  obtain ⟨⟨x, k, as⟩, l⟩ := d
  simp [specDecl, mapDeclM, spec_attrs env env' g as h hv, id_bind, id_pure, Id.run]

theorem spec_decls (ds : List (Located ImportDecl)) (h : Agree env env' g (occDecls ds))
    (hv : ds.flatMap (occAttrValues ·.desc.attributes) = []) :
    ds.mapM (specDecl env) = (mapDeclsM (M := Id) (G g) ds).mapM (specDecl env') := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [occDecls, List.flatMap_cons, agree_append] at h
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at hv
    simp [mapDeclsM, spec_decl env env' g d h.1 hv.1, ih h.2 hv.2, id_bind, id_pure, Id.run]

end

/-! ## Module fields -/

section
variable (env env' : List (String × CondValue)) (g : Cond → Cond)

theorem spec_field (f : ModuleField Loc) : Agree env env' g (occField f) →
    occUnwalkedField f = [] → ∀ loc,
    specField env ⟨f, loc⟩ = specField env' ⟨mapFieldM (M := Id) (G g) f, loc⟩ := by
  apply ModuleField.rec
    (motive_1 := fun f => Agree env env' g (occField f) → occUnwalkedField f = [] → ∀ loc,
      specField env ⟨f, loc⟩ = specField env' ⟨mapFieldM (M := Id) (G g) f, loc⟩)
    (motive_2 := fun b => Agree env env' g (occFieldBlock b) → occUnwalkedFieldBlock b = [] →
      specFieldsBody env b = specFieldsBody env' (mapFieldBlockM (M := Id) (G g) b) ∧
      specFieldsLocated env b = specFieldsLocated env' (mapFieldBlockM (M := Id) (G g) b))
    (motive_3 := fun o => Agree env env' g (occOptFieldBlock o) →
      occUnwalkedOptFieldBlock o = [] →
      specFieldsOpt env o = specFieldsOpt env' (mapOptFieldBlockM (M := Id) (G g) o) ∧
      (match o with | some e => specFieldsBody env e | none => pure []) =
        (match mapOptFieldBlockM (M := Id) (G g) o with
          | some e => specFieldsBody env' e | none => pure []))
    (motive_4 := fun fs => Agree env env' g (occLocatedFields fs) →
      occUnwalkedLocatedFields fs = [] →
      specFields env fs = specFields env' (mapLocatedFieldsM (M := Id) (G g) fs))
    (motive_5 := fun f => Agree env env' g (occLocatedField f) → occUnwalkedField f.desc = [] →
      specField env f = specField env' (mapLocatedFieldM (M := Id) (G g) f))
  case conditional =>
    intro c th el iht ihe h hu loc
    have hc : specEval env c = specEval env' (g c) := h c (by simp [occField])
    have ht : Agree env env' g (occFieldBlock th) := fun x hx => h x (by simp [occField, hx])
    have he : Agree env env' g (occOptFieldBlock el) := fun x hx => h x (by simp [occField, hx])
    simp only [occUnwalkedField, List.append_eq_nil_iff] at hu
    obtain ⟨ht1, ht2⟩ := iht ht hu.1
    obtain ⟨he1, he2⟩ := ihe he hu.2
    rw [specField.eq_def, specField.eq_def]
    simp only [mapFieldM, id_bind, id_pure, Id.run, hc, ht2, he1]
    congr 1
    funext r
    cases r <;> first | exact he2 | exact ht1 | rfl
  case func =>
    intro n t sg b a h hu loc
    obtain ⟨l, is⟩ := b
    simp only [occField, agree_append] at h
    simp only [occUnwalkedField] at hu
    simp [specField, mapFieldM, spec_instrs env env' g is h.1, spec_attrs env env' g a h.2 hu,
      id_bind, id_pure, Id.run]
  all_goals intros
  all_goals
    simp_all [mapFieldM, mapFieldBlockM, mapOptFieldBlockM, mapLocatedFieldsM, mapLocatedFieldM,
      occField, occFieldBlock, occOptFieldBlock, occLocatedFields, occLocatedField,
      occUnwalkedField, occUnwalkedFieldBlock, occUnwalkedOptFieldBlock, occUnwalkedLocatedFields,
      specField, specFields, specFieldsBody, specFieldsLocated, specFieldsOpt, agree_append,
      spec_one env env' g, spec_attrs env env' g, spec_decl env env' g,
      spec_decls env env' g, instrs_id g, optInstr_id g, memData_id g, dataMode_id g,
      elemMode_id g, attrs_id g, specAttrs_noGuards env, specAttrs_noGuards env',
      id_bind, id_pure, Id.run]

end

/-! ## `specialize` -/

section
variable (env env' : List (String × CondValue)) (g : Cond → Cond)

theorem spec_fields (fs : List (Located (ModuleField Loc))) (h : Agree env env' g (occLocatedFields fs))
    (hu : occUnwalkedLocatedFields fs = []) :
    specFields env fs = specFields env' (mapLocatedFieldsM (M := Id) (G g) fs) := by
  induction fs with
  | nil => simp [specFields, mapLocatedFieldsM, id_pure]
  | cons f fs ih =>
    obtain ⟨f, l⟩ := f
    simp only [occLocatedFields, occLocatedField, agree_append] at h
    simp only [occUnwalkedLocatedFields, List.append_eq_nil_iff] at hu
    simp [specFields, mapLocatedFieldsM, mapLocatedFieldM, spec_field env env' g f h.1 hu.1 l,
      ih h.2 hu.2, id_bind, id_pure, Id.run]

/-- `-D` specialization commutes with a rewriting the evaluator cannot tell apart on any
collected condition, where the two walks agree. -/
theorem specialize_mapModule (m : Module Loc) (henv : env ≠ []) (henv' : env' ≠ [])
    (hu : occUnwalkedModule m = []) (h : Agree env env' g (collect m)) :
    specialize env m = specialize env' (mapModule g m) := by
  rw [Outcomes.collect_eq_occModule] at h
  have hs := spec_fields env env' g m h hu
  have h1 : env.isEmpty = false := by cases env <;> simp_all
  have h2 : env'.isEmpty = false := by cases env' <;> simp_all
  simp only [specialize, h1, h2, Bool.false_eq_true, ↓reduceIte, mapModule, mapModuleM]
  rw [hs]
  rfl

end

/-! ## The bridge -/

theorem specEval_of_run {env : List (String × CondValue)} {c : Cond} {r : CondResult}
    (h : ∀ d, (evalCondM env c).run d = pure (r, d)) : specEval env c = pure r := by
  funext d
  show (specEval env c).run d = (pure r : SpecM CondResult).run d
  have hd := h d
  simp only [specEval, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure]
  rw [hd]
  rfl

theorem constCond_run (b : Bool) (env : List (String × CondValue)) (d : Array String) :
    (evalCondM env (constCond b)).run d = pure (.ofBool b, d) := by
  cases b <;> rfl

/-- The environment `Pipeline` specializes an applied configuration under. -/
abbrev cfgEnv : List (String × CondValue) := [("<configuration>", .bool true)]

/-- **The bridge**: for a full `-D` assignment of the scanned variables, any configuration
agreeing with it on every collected condition specializes, after `apply`, to the module
`-D` gives, where the two walks agree (`occUnwalkedModule m = []`). -/
theorem specialize_apply {m : Module Loc} {vs : Vars} {env : List (String × CondValue)}
    {ρ : Config} (hscan : (collect m).foldlM scan [] = .ok vs) (hA : Assigns vs env)
    (henv : env ≠ []) (hu : occUnwalkedModule m = [])
    (hρ : ∀ c ∈ collect m, evalCond env c = .ok (.ofBool (eval vs ρ c))) :
    specialize env m = specialize cfgEnv (apply vs ρ m) := by
  apply specialize_mapModule env cfgEnv _ m henv (by simp) hu
  intro c hc
  have hwf := Complete.wellFormed_of_scan hscan c hc
  have hrun := Complete.evalCondM_agrees hA hwf
  have hev : evalCond env c = .ok (.ofBool (eval vs (Complete.envConfig vs env) c)) :=
    Complete.evalCond_of_run (hrun #[])
  have hb : eval vs ρ c = eval vs (Complete.envConfig vs env) c := by
    have := (hρ c hc).symm.trans hev
    simp only [Except.ok.injEq] at this
    cases h1 : eval vs ρ c <;> cases h2 : eval vs (Complete.envConfig vs env) c <;>
      simp_all [CondResult.ofBool]
  rw [specEval_of_run hrun, specEval_of_run (constCond_run (eval vs ρ c) cfgEnv), hb]

/-- With a successful exploration, a kept configuration bridges every full assignment. -/
theorem specialize_representative {m : Module Loc} {vs : Vars} {cap budget : Nat}
    {cs : List Config} {env : List (String × CondValue)}
    (hscan : (collect m).foldlM scan [] = .ok vs) (hA : Assigns vs env) (henv : env ≠ [])
    (hu : occUnwalkedModule m = []) (hconf : configurations vs (collect m) cap budget = .ok cs) :
    ∃ ρ ∈ cs, specialize env m = specialize cfgEnv (apply vs ρ m) := by
  obtain ⟨ρ, hρ, h⟩ := Complete.configurations_complete_evalCond hscan hA hconf
  exact ⟨ρ, hρ, specialize_apply hscan hA henv hu h⟩

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.Bridge
