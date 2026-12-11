module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalLower.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalText.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalSource.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExpLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param MemPrefix Lower

private abbrev Field := Located (ModuleField Loc)
private theorem okBind {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

/-! ## Memory prefix action on either pass, including arbitrary incoming state -/

private theorem limits (m : Wasm.MemoryType) :
    limitsOf (MemPlain.waxAddr m.address) (some (UInt64.ofNat m.limits.min.val,
      m.limits.max.map fun x => UInt64.ofNat x.val)) none false = Bridge.toTargetMem m := by
  simp [limitsOf, Bridge.toTargetMem, Bridge.toTargetLimits, Function.comp_def]
  cases m.address <;> rfl

private theorem step (r : Site) (st : FieldState) (C : FieldCtx) :
    lowerLocatedRec r.field st C = .ok (advance [r] st C) := by
  have hl := limits r.key.1
  simp at hl
  simp [lowerLocatedRec, lowerField, Site.field, advance, segmentFields, guardedExportFields,
    exports, Site.out, named, MemGlobal.memory, hl]
  rfl

public theorem lowerPrefix (ss : List Site) (tail : Module Loc) (st : FieldState) (C : FieldCtx) :
    lowerFieldsRec (ss.map Site.field ++ tail) st C = lowerFieldsRec tail (advance ss st C) C := by
  induction ss generalizing st with
  | nil => simp [advance]
  | cons r ss ih =>
    simp only [List.map_cons, List.cons_append, lowerFieldsRec, step, okBind, ih]
    simp [advance, List.append_assoc]

/-! ## Recover the exported global at its actual parser locations -/

private structure Spans where
  field : Loc
  id : Loc
  outer : Loc
  op : Loc
  inner : Loc
  value : Loc
  attr : Loc

private def global (b : BitVec 32) (n : String) (l : Spans) : Field :=
  ⟨.global ⟨"g_0", l.id⟩ false (some .i32) (intLitAt b l.outer l.op l.inner)
    [exportNameAt n l.value l.attr], l.field⟩

private theorem tailOf (b : BitVec 32) (n : String) (p : Module Loc)
    (h : relocModule Loc.dummy p = MemGlobal.ast [] b n) : ∃ l, p = [global b n l] := by
  have name : Convert.globalName 0 = "g_0" := by
    simp only [Convert.globalName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]
    rfl
  have lit : Convert.unascribe (Convert.intLit .i32 b) = intLitAt b Loc.dummy Loc.dummy Loc.dummy := by
    change Convert.unascribe (intLitAt b _ _ _) = _
    unfold intLitAt; split <;> rfl
  simp only [MemGlobal.ast, name, lit, List.map_nil, List.zipIdx_nil, List.nil_append] at h
  rcases p with _ | ⟨⟨d, l⟩, _ | ⟨_, _⟩⟩ <;>
    simp [relocModule, relocLocatedFields, relocLocatedField, Convert.L, Located.noLoc] at h
  cases d <;> simp only [relocField, reduceCtorEq, ModuleField.global.injEq] at h
  rename_i x mutable ty init attrs
  obtain ⟨hx, rfl, ht, hi, ha⟩ := h
  obtain ⟨nm, lx⟩ := x
  simp [relocIdent, Convert.ident, Convert.L, Located.noLoc] at hx
  subst nm
  cases ty with
  | none => simp at ht
  | some ty =>
    simp only [Option.map_some, Option.some.injEq] at ht
    rw [ConstReloc.valType_inv (Or.inl rfl) ht]
    obtain ⟨lo, lop, li, rfl⟩ := intLitAt_of_reloc b hi
    simp only [List.map_eq_singleton_iff] at ha
    obtain ⟨⟨an, av, ag, asp⟩, rfl, ha⟩ := ha
    simp only [Convert.stringAttr, relocAttribute, Attribute.mk.injEq, Option.map_eq_none_iff] at ha
    obtain ⟨rfl, hv, rfl, -⟩ := ha
    cases av with
    | none => simp [relocOptInstr] at hv
    | some v =>
      simp only [relocOptInstr, Option.some.injEq] at hv
      obtain ⟨lv, rfl⟩ := ConstReloc.string_inv hv
      exact ⟨⟨l, lx, lo, lop, li, lv, asp⟩, rfl⟩

/-! ## Splice, check and collect passes -/

variable (ss : List Site) (b : BitVec 32) (n : String) (l : Spans)

private def source : Module Loc := ss.map Site.field ++ [global b n l]
private def output : List Target.Text.ModuleField :=
  ss.map Site.out ++ [gConstExpGlobalField n (Literal.intSpelling b)]

private theorem loop {β : Type} (next : β → Site → β) (tail : Module Loc) (z : β)
    (f : Field → β → Except String (ForInStep β))
    (h : ∀ r ∈ ss, ∀ s, f r.field s = pure (.yield (next s r))) :
    forIn (ss.map Site.field ++ tail) z f = forIn tail (ss.foldl next z) f := by
  induction ss generalizing z with
  | nil => rfl
  | cons r ss ih =>
    simp only [List.map_cons, List.cons_append, List.forIn_cons, h r (by simp), pure_bind, List.foldl_cons]
    exact ih _ (fun t ht => h t (by simp [ht]))

private theorem skip {β : Type} (tail : Module Loc) (z : β)
    (f : Field → β → Except String (ForInStep β)) (h : ∀ r ∈ ss, ∀ s, f r.field s = pure (.yield s)) :
    forIn (ss.map Site.field ++ tail) z f = forIn tail z f := by
  rw [loop ss (fun s _ => s) _ _ _ h]; simp

private theorem emptyMap {α : Type} : ss.flatMap (fun _ => ([] : List α)) = [] := by
  induction ss <;> simp_all

private theorem expanded : expandSplices (source ss b n l) = .ok (source ss b n l) := by
  simp only [expandSplices, source]
  rw [loop ss (fun (z : List (String × SubType) × Module Loc) r => (z.1, z.2 ++ [r.field]))]
  · have acc (z : List (String × SubType) × Module Loc) :
        (ss.foldl (fun s r => (s.1, s.2 ++ [r.field])) z).2 = z.2 ++ ss.map Site.field := by
      induction ss generalizing z <;> simp_all
    simp [global, acc]; rfl
  · intros; rfl

private theorem flat : flattenConditionals (source ss b n l) = source ss b n l := by
  have acc (z : Module Loc) : flattenConditionalsRev (source ss b n l) z =
      (source ss b n l).reverse ++ z := by
    induction ss generalizing z <;> simp_all [source, flattenConditionalsRev,
      flattenConditionalsLocatedRev, flattenConditionalsFieldRev, Site.field, global]
  simp [flattenConditionals, acc]

private theorem declarations :
    declaresCustomDescriptors (source ss b n l) = false ∧
    Check.usesCustomDescriptors (source ss b n l) = false ∧
    DeclaredFeatures.declares (source ss b n l) "compact-import-section" = false ∧
    featureAnnotations (source ss b n l) = .ok [] ∧ Reuse.sigsOf (source ss b n l) = [] := by
  simp [source, global, declaresCustomDescriptors, Check.usesCustomDescriptors, Check.valUsesExact,
    DeclaredFeatures.declares, featureAnnotations, Reuse.sigsOf, List.flatMap_map, Site.field,
    Function.comp_def, emptyMap]; rfl

private theorem checkedNames : Check.checkTypeNames (source ss b n l) = .ok () := by
  simp only [Check.checkTypeNames, source]
  rw [skip ss] <;> try { intros; rfl }
  simp [List.filterMap_map, Function.comp_def, Site.field, global, Check.reservedTypeNames]; rfl

private theorem checked (hv : ∀ s ∈ ss, s.key.1.Valid) : Check.checkModule (source ss b n l) = .ok () := by
  have he : exports "g_0" [exportNameAt n l.value l.attr] = .ok [n] := exports_kfnAt _ _ _ _
  have ha : Check.checkAttrs ["export"] [exportNameAt n l.value l.attr] = .ok () := by with_unfolding_all rfl
  unfold Check.checkModule
  rw [checkedNames]
  simp [okBind, source, Check.declaredSigs, List.flatMap_map, global, Site.field,
    Check.reservedTypeNames, emptyMap]
  rw [skip ss]
  · simp [Function.comp_def, Site.field, Check.allowedAttrs, he, ha, okBind]
    with_unfolding_all rfl
  · intro r hr s
    have hm := MemPlain.checkMemory_of_valid r.key.1 (hv r hr)
    simp at hm
    simp [Site.field, hm, Check.checkAttrs, exports]; rfl

private def tys := [("<string>", stringType)]
private def binding (r : Site) : String × AddrType × Option Nat × Bool :=
  (Convert.memName r.key.2, MemPlain.waxAddr r.key.1.address, none, false)
private def env : Elab.ModuleEnv := { types := tys, recGroups := [["<string>"]], memories := ss.map binding }

private theorem collect : collectEnv (source ss b n l) = .ok (tys, env ss) := by
  simp only [collectEnv, source]
  rw [skip ss] <;> try { intros; rfl }
  simp only [List.forIn_cons, List.forIn_nil, global, pure_bind]
  let next (s : List (String × SubType) × Elab.ModuleEnv) (r : Site) :=
    (s.1, { s.2 with memories := s.2.memories ++ [binding r] })
  rw [loop ss next]
  · have acc (s : List (String × SubType) × Elab.ModuleEnv) :
        ss.foldl next s = (s.1, {s.2 with memories := s.2.memories ++ ss.map binding}) := by
      induction ss generalizing s <;> simp_all [next]
    rw [acc]
    simp [Site.field, Function.comp_def]
    with_unfolding_all rfl
  · intros; simp [Site.field, next, binding]

/-! ## Both production passes and postprocessing -/

private theorem pass (C : FieldCtx) (fr : List (String × String × Bool))
    (hc : C.cfg = Elab.configWith fr false) (hf : C.opts.collectForms = false) :
    ∃ st, lowerFields C (source ss b n l) {env := env ss} = .ok st ∧
      st.out = output ss b n ∧ st.name = none := by
  simp only [source, lowerFields, lowerPrefix, lowerFieldsRec, bind_pure, global,
    lowerLocatedRec_exportI32 _ _ _ _ _ _ _ _ _ _ C fr false hc hf]
  exact ⟨_, rfl, rfl, rfl⟩

private theorem refs : (output ss b n).flatMap (fun f => fieldTypeRefs f ++ (fieldInstrs f).flatMap typeRefs) = [] := by
  simp [output, gConstExpGlobalField, Site.out, MemGlobal.memory, List.flatMap_map, fieldTypeRefs,
    fieldTypeRefsRev, fieldTypeRefsLeaf, fieldInstrs, fieldInstrsRev, fieldInstrsLeaf, valRef, emptyMap]
  have hc (s : String) : Target.preorderList ([.const (.i32 s)] : List Target.TInstr) =
      [.const (.i32 s)] := by with_unfolding_all rfl
  simp only [hc, List.mem_singleton, forall_eq]
  with_unfolding_all rfl

private theorem synth (f : String → String) (d : Bool) : synthesizedFields f [] (output ss b n) d = [] := by
  unfold synthesizedFields
  rw [refs]
  simp [output, gConstExpGlobalField, Site.out, MemGlobal.memory, List.flatMap_map, emptyMap,
    show HashOrder.foldOrder [] = [] from rfl]

private theorem order : reorderGuarded (output ss b n) = output ss b n := by
  have rows : (flattenGuarded (output ss b n) [] 0).1 = (output ss b n).map (fun f => ([], f)) := by
    induction ss <;> simp_all [output, flattenGuarded, flattenGuardedField, gConstExpGlobalField,
      Site.out, MemGlobal.memory]
  have test : reorderGuardedNeeded (output ss b n) = false := by
    unfold reorderGuardedNeeded
    rw [rows]
    simp only [output, List.foldl_map, List.foldl_append, List.foldl_cons, isDefiningField, isImportField,
      Site.out, MemGlobal.memory, gConstExpGlobalField, Bool.false_eq_true, ↓reduceIte, List.foldl_nil]
    have acc (z : List Guard × Bool) : (ss.foldl (fun s _ => ([] :: s.1, s.2)) z).2 = z.2 := by
      clear rows
      induction ss generalizing z with
      | nil => rfl
      | cons r ss ih => exact ih ([] :: z.1, z.2)
    exact acc ([], false)
  simp [reorderGuarded, test]

private def context (m : Module Loc) : FieldCtx :=
  let cfgOf := fun run => Elab.configWith (funcRefsOf run false) false
  let reuse := { Reuse.top m [] with visibleSigs := none }
  { types := tys, env0 := env ss, cfg := cfgOf m, cfgOf, lanes := lanesWith {},
    info := { typeInfo tys with remap := reuse.remap }, opts := {}, module_ := m,
    selection := fun _ => none, reuse }

private theorem lower (hv : ∀ s ∈ ss, s.key.1.Valid) :
    lowerModule (source ss b n l) = .ok { fields := output ss b n } := by
  let m := source ss b n l
  let C := context ss m
  obtain ⟨pre, hpre, _, _⟩ := pass ss b n l {C with globalsOnly := true} (funcRefsOf m false) rfl rfl
  obtain ⟨st, hfin, hout, hname⟩ := pass ss b n l
    {C with allDefined := pre.defined, allGlobals := pre.env.globals} (funcRefsOf m false) rfl rfl
  obtain ⟨hd, hu, hcompact, hf, hsi⟩ := declarations ss b n l
  unfold lowerModule lowerModuleProv lowerModuleAll
  simp only [expanded, checked ss b n l hv, flat, collect, okBind, hd, hu, hcompact, hsi, Check.checkFeatures,
    customDescriptorsOn, DeclaredFeatures.checkCompactImports, DeclaredFeatures.compactImportsOn,
    Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind, Option.map_none,
    Option.getD_none, List.reverse_nil, List.find?_nil]
  erw [hpre, okBind, hfin, okBind, hout, hname, refs]
  simp only [List.find?_nil, synth, hf, okBind, List.append_nil, order]
  rfl

/-! ## From actual parser locations to exact Core equality -/

open MemGlobal

public theorem canonical_core (rs : List Row) (b : BitVec 32) (n : String) :
    core (canonical rs) b n = core rs b n := by
  simp [core, canonical, named, Function.comp_def]

public theorem located (rs : List Row) (b : BitVec 32) (n : String) (hv : ∀ r ∈ rs, r.2.Valid)
    (p : Module Loc) (hp : relocModule Loc.dummy p = ast rs b n) :
    lowerModule p = .ok (lowered (canonical rs) (some "g_0") b n) := by
  obtain ⟨ss, q, keys, rfl, hq⟩ := splitLocated (rs.map Prod.snd) 0 (ast [] b n) p hp
  obtain ⟨l, rfl⟩ := tailOf b n q hq
  have mems : ss.map (fun s => s.key.1) = rs.map Prod.snd := by
    simpa [Function.comp_def] using congrArg (List.map Prod.fst) keys
  have valid : ∀ s ∈ ss, s.key.1.Valid := by
    intro s hs
    have hm : s.key.1 ∈ rs.map Prod.snd := mems ▸ List.mem_map.mpr ⟨s, hs, rfl⟩
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
    rw [← he]; exact hv r hr
  change lowerModule (source ss b n l) = _
  rw [lower ss b n l valid]
  simp [lowered, canonical, ← keys, output, Site.out, Function.comp_def, gConstExpGlobalField]

public theorem pipeline (rs : List Row) (b : BitVec 32) (n : String) (hv : ∀ r ∈ rs, r.2.Valid) :
    RoundTrip.pipeline (core rs b n) = .ok (core rs b n) := by
  obtain ⟨p, hp, he⟩ := MemGlobal.sourcePrefix rs b n hv
  simp only [RoundTrip.pipeline, hp, okBind, RoundTrip.compileCore, located rs b n hv p he]
  change resolveToCore (lowered (canonical rs) (some "g_0") b n) = _
  rw [MemGlobal.readback, canonical_core]

public theorem pipeline_iff (rs : List Row) (b : BitVec 32) (n : String) :
    RoundTrip.pipeline (core rs b n) = .ok (core rs b n) ↔ ∀ r ∈ rs, r.2.Valid := by
  refine ⟨?_, pipeline rs b n⟩
  intro h
  apply (MemGlobal.validates_iff rs b n).mp
  cases hv : Wasm.Validation.validate? (core rs b n) with
  | some t => rfl
  | none =>
    have bad : Input.ofModule (core rs b n) = .error .invalid := by
      unfold Input.ofModule
      split
      · rename_i he; rw [hv] at he; cases he
      · rfl
    simp only [RoundTrip.pipeline, RoundTrip.sourcePrefix, Convert.decompile, bad] at h
    contradiction

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalLower
