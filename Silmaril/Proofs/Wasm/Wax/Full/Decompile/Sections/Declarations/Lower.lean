module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExpLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Loops
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalText.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstInitElab.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations
open Silmaril.Wasm.Wax.Full.Decompile.Param Lower

private theorem okBind {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

private theorem step (r : Site) (st : FieldState) (C : FieldCtx)
    (fr : List (String × String × Bool)) (cd : Bool)
    (hc : C.cfg = Elab.configWith fr cd) (hf : C.opts.collectForms = false) :
    lowerLocatedRec r.field st C = .ok (advance [r] st C) := by
  let b := r.key.1.bits
  have el := elabChecked_intLitAt fr cd b r.outer r.op r.inner st.env
  rw [← hc] at el
  simp only [Site.field, lowerLocatedRec]
  exact GlobalStep.lowerField_global_i32 _ _ _ _ _ _ C (.inr (instrItems_intLitAt b _ _ _)) hf
    _ _ el (constant_typedIntLit _ _ b _ _ _ _ _ rfl) _ _
    (lowerWith_typedIntLit C.lanes _ {} b _ _ _ _ _ rfl rfl
      (valType_typedIntLeaf C.info b r.outer r.inner))

public theorem lowerPrefix (ss : List Site) (tail : Module Loc) (st : FieldState) (C : FieldCtx)
    (fr : List (String × String × Bool)) (cd : Bool)
    (hc : C.cfg = Elab.configWith fr cd) (hf : C.opts.collectForms = false) :
    lowerFieldsRec (ss.map Site.field ++ tail) st C = lowerFieldsRec tail (advance ss st C) C := by
  induction ss generalizing st with
  | nil => simp [advance]
  | cons r ss ih =>
    simp only [List.map_cons, List.cons_append, lowerFieldsRec, step r st C fr cd hc hf, okBind, ih]
    simp [advance, List.append_assoc]

private theorem exportStep (r : ExportSite) (st : FieldState) (C : FieldCtx)
    (fr : List (String × String × Bool)) (cd : Bool)
    (hc : C.cfg = Elab.configWith fr cd) (hf : C.opts.collectForms = false) :
    lowerLocatedRec r.field st C = .ok (advanceExports [r] st C) := by
  rcases r with ⟨⟨⟨g, _ | n⟩, i⟩, lf, lx, lo, lop, li, lv, la⟩
  · exact step ⟨(g, i), lf, lx, lo, lop, li⟩ st C fr cd hc hf
  · exact lowerLocatedRec_namedExportI32 (Convert.globalName i) g.isMut g.bits n
      lf lx lo lop li lv la st C fr cd hc hf

public theorem lowerExportPrefix (ss : List ExportSite) (tail : Module Loc) (st : FieldState)
    (C : FieldCtx) (fr : List (String × String × Bool)) (cd : Bool)
    (hc : C.cfg = Elab.configWith fr cd) (hf : C.opts.collectForms = false) :
    lowerFieldsRec (ss.map ExportSite.field ++ tail) st C =
      lowerFieldsRec tail (advanceExports ss st C) C := by
  induction ss generalizing st with
  | nil => simp [advanceExports]
  | cons r ss ih =>
    simp only [List.map_cons, List.cons_append, lowerFieldsRec, exportStep r st C fr cd hc hf,
      okBind, ih]
    simp [advanceExports, List.append_assoc]

/-! Recover each parser span before checking the located module. -/

private theorem invertAttrs (g : Slot) (attrs : List Attribute)
    (h : attrs.map (relocAttribute Loc.dummy) =
      g.names.map (fun n => exportNameAt n .dummy .dummy)) :
    ∃ lv la, attrs = g.names.map (fun n => exportNameAt n lv la) := by
  rcases g with ⟨c, _ | n⟩
  · simp [Slot.names] at h
    exact ⟨.dummy, .dummy, h⟩
  · change attrs.map _ = [exportNameAt n .dummy .dummy] at h
    obtain ⟨⟨an, av, ag, asp⟩, rfl, ha⟩ := List.map_eq_singleton_iff.mp h
    simp only [exportNameAt, relocAttribute, Attribute.mk.injEq, Option.map_eq_none_iff] at ha
    obtain ⟨rfl, hv, rfl, -⟩ := ha
    cases av with
    | none => simp [relocOptInstr] at hv
    | some v =>
      simp only [relocOptInstr, Option.some.injEq] at hv
      obtain ⟨lv, rfl⟩ := ConstReloc.string_inv hv
      exact ⟨lv, asp, rfl⟩

private theorem invert (x : Slot × Nat) (f : Located (ModuleField Loc))
    (h : relocLocatedField Loc.dummy f = ExportSite.field { key := x }) :
    ∃ s : ExportSite, s.key = x ∧ f = s.field := by
  obtain ⟨d, l⟩ := f
  simp [relocLocatedField, ExportSite.field] at h
  cases d <;> simp only [relocField, reduceCtorEq, ModuleField.global.injEq] at h
  rename_i y mutable ty init attrs
  obtain ⟨hy, rfl, ht, hi, ha⟩ := h
  obtain ⟨nm, ly⟩ := y
  simp [relocIdent] at hy
  subst nm
  obtain ⟨lv, la, rfl⟩ := invertAttrs x.1 attrs ha
  cases ty with
  | none => simp at ht
  | some ty =>
    simp only [Option.map_some, Option.some.injEq] at ht
    rw [ConstReloc.valType_inv (Or.inl rfl) ht]
    obtain ⟨lo, lop, li, rfl⟩ := intLitAt_of_reloc x.1.cell.bits hi
    exact ⟨⟨x, l, ly, lo, lop, li, lv, la⟩, rfl, rfl⟩

private theorem sites (xs : List (Slot × Nat)) (p : Module Loc)
    (hp : relocModule Loc.dummy p = xs.map (fun x => ExportSite.field { key := x })) :
    ∃ ss : List ExportSite, ss.map ExportSite.key = xs ∧ p = ss.map ExportSite.field := by
  induction xs generalizing p with
  | nil => cases p <;> simp [relocModule, relocLocatedFields] at hp; exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    cases p <;> simp [relocModule, relocLocatedFields] at hp
    obtain ⟨s, hs, rfl⟩ := invert x _ hp.1
    obtain ⟨ss, hss, rfl⟩ := ih _ hp.2
    exact ⟨s :: ss, by simp [hs, hss], rfl⟩

variable (ms : List MemPrefix.Site) (gs : List ExportSite)

private def source := ms.map MemPrefix.Site.field ++ gs.map ExportSite.field
private def output := ms.map MemPrefix.Site.out ++
  gs.map (fun s => exportSymbolic s.key.1 (some (Convert.globalName s.key.2)))

/-! Module preparation and environment collection. Only memories extend the initial environment. -/

private theorem expanded : expandSplices (source ms gs) = .ok (source ms gs) := by
  let add {α : Type} (f : α → Located (ModuleField Loc)) (z : List (String × SubType) × Module Loc)
      (x : α) := (z.1, z.2 ++ [f x])
  have acc {α : Type} (xs : List α) (f : α → Located (ModuleField Loc))
      (z : List (String × SubType) × Module Loc) :
      (xs.foldl (add f) z).2 = z.2 ++ xs.map f := by
    induction xs generalizing z <;> simp_all [add]
  simp only [expandSplices, source]
  rw [loops (add MemPrefix.Site.field) (add ExportSite.field)] <;> try { intros; rfl }
  simp [acc]; rfl

private theorem flat : flattenConditionals (source ms gs) = source ms gs := by
  have acc (z : Module Loc) : flattenConditionalsRev (source ms gs) z =
      (source ms gs).reverse ++ z := by
    induction ms generalizing z with
    | nil =>
      induction gs generalizing z <;> simp_all [source, flattenConditionalsRev,
        flattenConditionalsLocatedRev, flattenConditionalsFieldRev, ExportSite.field]
    | cons m ms ih =>
      simp_all [source, flattenConditionalsRev, flattenConditionalsLocatedRev,
        flattenConditionalsFieldRev, MemPrefix.Site.field]
  simp [flattenConditionals, acc]

private theorem declarations :
    declaresCustomDescriptors (source ms gs) = false ∧
    Check.usesCustomDescriptors (source ms gs) = false ∧
    DeclaredFeatures.declares (source ms gs) "compact-import-section" = false ∧
    featureAnnotations (source ms gs) = .ok [] ∧ Reuse.sigsOf (source ms gs) = [] := by
  simp [source, declaresCustomDescriptors, Check.usesCustomDescriptors, Check.valUsesExact,
    DeclaredFeatures.declares, featureAnnotations, Reuse.sigsOf, List.flatMap_map,
    MemPrefix.Site.field, ExportSite.field, Function.comp_def, emptyMap]; rfl

private theorem checkedNames : Check.checkTypeNames (source ms gs) = .ok () := by
  simp only [Check.checkTypeNames, source]
  rw [skip] <;> try { intros; rfl }
  simp [List.filterMap_map, Function.comp_def, ExportSite.field, MemPrefix.Site.field,
    Check.reservedTypeNames]; rfl

private theorem noDup (ns : List String) (hn : ns.Nodup) : Check.checkModule.dup ns = none := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨h, ht⟩ := List.nodup_cons.mp hn
    simp [Check.checkModule.dup, h, ih ht]

private theorem checked (hv : ∀ s ∈ ms, s.key.1.Valid)
    (hn : (gs.flatMap fun s => s.key.1.names).Nodup) : Check.checkModule (source ms gs) = .ok () := by
  let next (s : List String × List String × Nat) (r : ExportSite) :=
    (s.1 ++ r.key.1.names, s.2)
  have acc (s : List String × List String × Nat) :
      gs.foldl next s = (s.1 ++ gs.flatMap (fun r => r.key.1.names), s.2) := by
    clear hn
    induction gs generalizing s <;> simp_all [next]
  unfold Check.checkModule
  rw [checkedNames]
  simp [okBind, source, Check.declaredSigs, List.flatMap_map, MemPrefix.Site.field, ExportSite.field,
    Check.reservedTypeNames, emptyMap]
  rw [loops (fun s _ => s) next]
  · simp [acc, Function.comp_def, ExportSite.field, MemPrefix.Site.field, noDup _ hn]
    with_unfolding_all rfl
  · intro r hr s
    have hm := MemPlain.checkMemory_of_valid r.key.1 (hv r hr)
    simp at hm
    simp [MemPrefix.Site.field, hm, Check.checkAttrs, exports]; rfl
  · rintro ⟨⟨⟨g, _ | n⟩, i⟩, lf, lx, lo, lop, li, lv, la⟩ _ s
    · simp [ExportSite.field, Slot.names, Check.checkAttrs, exports, next]
    · have he : exports (Convert.globalName i) [exportNameAt n lv la] = .ok [n] :=
        exports_kfnAt _ _ _ _
      have ha : Check.checkAttrs ["export"] [exportNameAt n lv la] = .ok () := by
        with_unfolding_all rfl
      simp [ExportSite.field, Slot.names, Check.allowedAttrs, he, ha, okBind, next]; rfl

private def tys := [("<string>", stringType)]
private def binding (r : MemPrefix.Site) : String × AddrType × Option Nat × Bool :=
  (Convert.memName r.key.2, MemPlain.waxAddr r.key.1.address, none, false)
private def env : Elab.ModuleEnv := { types := tys, recGroups := [["<string>"]], memories := ms.map binding }

private theorem collect : collectEnv (source ms gs) = .ok (tys, env ms) := by
  simp only [collectEnv, source]
  rw [skip] <;> try { intros; rfl }
  simp only [pure_bind]
  let next (s : List (String × SubType) × Elab.ModuleEnv) (r : MemPrefix.Site) :=
    (s.1, { s.2 with memories := s.2.memories ++ [binding r] })
  rw [loops next (fun s _ => s)]
  · have acc (s : List (String × SubType) × Elab.ModuleEnv) :
        ms.foldl next s = (s.1, {s.2 with memories := s.2.memories ++ ms.map binding}) := by
      induction ms generalizing s <;> simp_all [next]
    rw [acc]
    simp [ExportSite.field, MemPrefix.Site.field, Function.comp_def]
    with_unfolding_all rfl
  · intros; simp [MemPrefix.Site.field, next, binding]
  · intros; rfl

/-! Both production passes and postprocessing. -/

private theorem pass (C : FieldCtx) (fr : List (String × String × Bool))
    (hc : C.cfg = Elab.configWith fr false) (hf : C.opts.collectForms = false) :
    ∃ st, lowerFields C (source ms gs) {env := env ms} = .ok st ∧
      st.out = output ms gs ∧ st.name = none := by
  have last := lowerExportPrefix gs [] (MemPrefix.advance ms {env := env ms} C) C fr false hc hf
  rw [List.append_nil] at last
  simp only [source, lowerFields, MemPrefix.lowerPrefix, last, lowerFieldsRec]
  exact ⟨_, rfl, rfl, rfl⟩

private theorem refs : (output ms gs).flatMap
    (fun f => fieldTypeRefs f ++ (fieldInstrs f).flatMap typeRefs) = [] := by
  have hc (s : String) : Target.preorderList ([.const (.i32 s)] : List Target.TInstr) =
      [.const (.i32 s)] := by with_unfolding_all rfl
  have ht (s : String) : typeRefs (.const (.i32 s)) = [] := by with_unfolding_all rfl
  simp [output, exportSymbolic, MemPrefix.Site.out, MemGlobal.memory, List.flatMap_map, fieldTypeRefs,
    fieldTypeRefsRev, fieldTypeRefsLeaf, fieldInstrs, fieldInstrsRev, fieldInstrsLeaf, valRef,
    emptyMap, hc, ht]

private theorem synth (f : String → String) (d : Bool) : synthesizedFields f [] (output ms gs) d = [] := by
  unfold synthesizedFields
  rw [refs]
  simp [output, exportSymbolic, MemPrefix.Site.out, MemGlobal.memory, List.flatMap_map, emptyMap,
    show HashOrder.foldOrder [] = [] from rfl]

private theorem order : reorderGuarded (output ms gs) = output ms gs := by
  have rows : (flattenGuarded (output ms gs) [] 0).1 = (output ms gs).map (fun f => ([], f)) := by
    induction ms with
    | nil => induction gs <;> simp_all [output, flattenGuarded, flattenGuardedField, exportSymbolic]
    | cons m ms ih => simp_all [output, flattenGuarded, flattenGuardedField, MemPrefix.Site.out,
        MemGlobal.memory]
  have test : reorderGuardedNeeded (output ms gs) = false := by
    unfold reorderGuardedNeeded
    rw [rows]
    have acc {α : Type} (xs : List α) (z : List Guard × Bool) :
        (xs.foldl (fun s _ => ([] :: s.1, s.2)) z).2 = z.2 := by
      induction xs generalizing z with
      | nil => rfl
      | cons r xs ih => exact ih ([] :: z.1, z.2)
    simp only [output, List.foldl_map, List.foldl_append, isDefiningField, isImportField,
      MemPrefix.Site.out, MemGlobal.memory, exportSymbolic, Bool.false_eq_true, ↓reduceIte, acc]
  simp [reorderGuarded, test]

private def context (m : Module Loc) : FieldCtx :=
  let cfgOf := fun run => Elab.configWith (funcRefsOf run false) false
  let reuse := { Reuse.top m [] with visibleSigs := none }
  { types := tys, env0 := env ms, cfg := cfgOf m, cfgOf, lanes := lanesWith {},
    info := { typeInfo tys with remap := reuse.remap }, opts := {}, module_ := m,
    selection := fun _ => none, reuse }

private theorem lower (hv : ∀ s ∈ ms, s.key.1.Valid)
    (hn : (gs.flatMap fun s => s.key.1.names).Nodup) :
    lowerModule (source ms gs) = .ok { fields := output ms gs } := by
  let m := source ms gs
  let C := context ms m
  obtain ⟨pre, hpre, _, _⟩ := pass ms gs {C with globalsOnly := true} (funcRefsOf m false) rfl rfl
  obtain ⟨st, hfin, hout, hname⟩ := pass ms gs
    {C with allDefined := pre.defined, allGlobals := pre.env.globals} (funcRefsOf m false) rfl rfl
  obtain ⟨hd, hu, hcompact, hf, hsi⟩ := declarations ms gs
  unfold lowerModule lowerModuleProv lowerModuleAll
  simp only [expanded, checked ms gs hv hn, flat, collect, okBind, hd, hu, hcompact, hsi, Check.checkFeatures,
    customDescriptorsOn, DeclaredFeatures.checkCompactImports, DeclaredFeatures.compactImportsOn,
    Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind, Option.map_none,
    Option.getD_none, List.reverse_nil, List.find?_nil]
  erw [hpre, okBind, hfin, okBind, hout, hname, refs]
  simp only [List.find?_nil, synth, hf, okBind, List.append_nil, order]
  rfl

public theorem exportLocated (mems : List Wasm.MemoryType) (slots : List Slot)
    (hv : ∀ mt ∈ mems, mt.Valid) (hn : (names slots).Nodup)
    (p : Module Loc) (hp : relocModule Loc.dummy p = exportAst mems slots) :
    lowerModule p = .ok (exportLowered mems slots) := by
  obtain ⟨ss, q, keys, rfl, hq⟩ := MemPrefix.splitLocated mems 0 _ p hp
  obtain ⟨ts, kt, rfl⟩ := sites slots.zipIdx q hq
  have hm : ss.map (fun s => s.key.1) = mems := by
    simpa [Function.comp_def] using congrArg (List.map Prod.fst) keys
  have valid : ∀ s ∈ ss, s.key.1.Valid := fun s hs =>
    hv _ (hm ▸ List.mem_map.mpr ⟨s, hs, rfl⟩)
  change lowerModule (source ss ts) = _
  have hns : (ts.flatMap fun s => s.key.1.names).Nodup := by
    have hkeys : ts.map (fun s => s.key.1) = slots := by
      simpa [Function.comp_def] using congrArg (List.map Prod.fst) kt
    simpa [names, ← hkeys, List.flatMap_map] using hn
  rw [lower ss ts valid hns]
  simp [exportLowered, exportText, ← keys, ← kt, output, MemPrefix.Site.out, Function.comp_def]

public theorem located (mems : List Wasm.MemoryType) (cells : List Cell)
    (hv : ∀ mt ∈ mems, mt.Valid) (p : Module Loc) (hp : relocModule Loc.dummy p = ast mems cells) :
    lowerModule p = .ok (lowered mems cells) := by
  let slots := cells.map fun g => (⟨g, none⟩ : Slot)
  have hn : (names slots).Nodup := by
    simp [names, slots, List.flatMap_map, Slot.names, emptyMap]
  have ha : exportAst mems slots = ast mems cells := by
    simp only [exportAst, ast, slots, ← List.map_zipIdx, List.map_map]; rfl
  have hl : exportLowered mems slots = lowered mems cells := by
    simp only [exportLowered, exportText, lowered, slots, ← List.map_zipIdx, List.map_map]; rfl
  rw [← hl]
  exact exportLocated mems slots hv hn p (hp.trans ha.symm)

public theorem exportGroups (mems : List Wasm.MemoryType) (slots : List Slot) :
    globalExportGroups (exportLowered mems slots) = slots.map Slot.names := by
  simp [globalExportGroups, exportLowered, exportText, exportSymbolic, MemGlobal.memory,
    List.filterMap_map, Function.comp_def]
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map Slot.names) (List.zipIdx_map_fst 0 slots)

public theorem liftExports (slots : List Slot) (k : Nat) (hcap : k + slots.length ≤ 2^32) :
    liftGlobalExports (slots.map Slot.names) k =
      (exportList slots k).map Bridge.toTargetExport := by
  rw [liftGlobalExports, ← List.map_zipIdx, List.flatMap_map, exportList, List.map_flatMap]
  apply List.flatMap_congr
  intro x hx
  have hi : x.2 < 2^32 := by
    have := List.snd_lt_of_mem_zipIdx hx
    omega
  simp only [atIndex, List.map_map, Prod.map_fst, Prod.map_snd, id_eq, Function.comp_def,
    Bridge.toTargetExport]
  apply List.map_congr_left
  intro n _
  change Target.Export.mk n .global x.2 = Target.Export.mk n .global (x.2 % 2^32)
  rw [Nat.mod_eq_of_lt hi]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations
