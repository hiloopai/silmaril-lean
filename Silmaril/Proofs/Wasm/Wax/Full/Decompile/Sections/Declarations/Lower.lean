module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Defs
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

/-! Recover each parser span before checking the located module. -/

private theorem invert (x : Cell × Nat) (f : Located (ModuleField Loc))
    (h : relocLocatedField Loc.dummy f = Site.field { key := x }) :
    ∃ s : Site, s.key = x ∧ f = s.field := by
  obtain ⟨d, l⟩ := f
  simp [relocLocatedField, Site.field] at h
  cases d <;> simp only [relocField, reduceCtorEq, ModuleField.global.injEq] at h
  rename_i y mutable ty init attrs
  obtain ⟨hy, rfl, ht, hi, ha⟩ := h
  obtain ⟨nm, ly⟩ := y
  simp [relocIdent] at hy
  simp at ha
  subst nm attrs
  cases ty with
  | none => simp at ht
  | some ty =>
    simp only [Option.map_some, Option.some.injEq] at ht
    rw [ConstReloc.valType_inv (Or.inl rfl) ht]
    obtain ⟨lo, lop, li, rfl⟩ := intLitAt_of_reloc x.1.bits hi
    exact ⟨⟨x, l, ly, lo, lop, li⟩, rfl, rfl⟩

private theorem sites (xs : List (Cell × Nat)) (p : Module Loc)
    (hp : relocModule Loc.dummy p = xs.map (fun x => Site.field { key := x })) :
    ∃ ss : List Site, ss.map Site.key = xs ∧ p = ss.map Site.field := by
  induction xs generalizing p with
  | nil => cases p <;> simp [relocModule, relocLocatedFields] at hp; exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    cases p <;> simp [relocModule, relocLocatedFields] at hp
    obtain ⟨s, hs, rfl⟩ := invert x _ hp.1
    obtain ⟨ss, hss, rfl⟩ := ih _ hp.2
    exact ⟨s :: ss, by simp [hs, hss], rfl⟩

variable (ms : List MemPrefix.Site) (gs : List Site)

private def source := ms.map MemPrefix.Site.field ++ gs.map Site.field
private def output := ms.map MemPrefix.Site.out ++
  gs.map (fun s => symbolic s.key.1 (some (Convert.globalName s.key.2)))

/-! Module preparation and environment collection. Only memories extend the initial environment. -/

private theorem expanded : expandSplices (source ms gs) = .ok (source ms gs) := by
  let add {α : Type} (f : α → Located (ModuleField Loc)) (z : List (String × SubType) × Module Loc)
      (x : α) := (z.1, z.2 ++ [f x])
  have acc {α : Type} (xs : List α) (f : α → Located (ModuleField Loc))
      (z : List (String × SubType) × Module Loc) :
      (xs.foldl (add f) z).2 = z.2 ++ xs.map f := by
    induction xs generalizing z <;> simp_all [add]
  simp only [expandSplices, source]
  rw [loops (add MemPrefix.Site.field) (add Site.field)] <;> try { intros; rfl }
  simp [acc]; rfl

private theorem flat : flattenConditionals (source ms gs) = source ms gs := by
  have acc (z : Module Loc) : flattenConditionalsRev (source ms gs) z =
      (source ms gs).reverse ++ z := by
    induction ms generalizing z with
    | nil =>
      induction gs generalizing z <;> simp_all [source, flattenConditionalsRev,
        flattenConditionalsLocatedRev, flattenConditionalsFieldRev, Site.field]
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
    MemPrefix.Site.field, Site.field, Function.comp_def, emptyMap]; rfl

private theorem checkedNames : Check.checkTypeNames (source ms gs) = .ok () := by
  simp only [Check.checkTypeNames, source]
  rw [skip] <;> try { intros; rfl }
  simp [List.filterMap_map, Function.comp_def, Site.field, MemPrefix.Site.field,
    Check.reservedTypeNames]; rfl

private theorem checked (hv : ∀ s ∈ ms, s.key.1.Valid) : Check.checkModule (source ms gs) = .ok () := by
  unfold Check.checkModule
  rw [checkedNames]
  simp [okBind, source, Check.declaredSigs, List.flatMap_map, MemPrefix.Site.field, Site.field,
    Check.reservedTypeNames, emptyMap]
  rw [skip]
  · simp [Function.comp_def, Site.field, MemPrefix.Site.field]; with_unfolding_all rfl
  · intro r hr s
    have hm := MemPlain.checkMemory_of_valid r.key.1 (hv r hr)
    simp at hm
    simp [MemPrefix.Site.field, hm, Check.checkAttrs, exports]; rfl
  · intros; simp [Site.field, Check.checkAttrs, exports]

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
    simp [Site.field, MemPrefix.Site.field, Function.comp_def]
    with_unfolding_all rfl
  · intros; simp [MemPrefix.Site.field, next, binding]
  · intros; rfl

/-! Both production passes and postprocessing. -/

private theorem pass (C : FieldCtx) (fr : List (String × String × Bool))
    (hc : C.cfg = Elab.configWith fr false) (hf : C.opts.collectForms = false) :
    ∃ st, lowerFields C (source ms gs) {env := env ms} = .ok st ∧
      st.out = output ms gs ∧ st.name = none := by
  have last := lowerPrefix gs [] (MemPrefix.advance ms {env := env ms} C) C fr false hc hf
  rw [List.append_nil] at last
  simp only [source, lowerFields, MemPrefix.lowerPrefix, last, lowerFieldsRec]
  exact ⟨_, rfl, rfl, rfl⟩

private theorem refs : (output ms gs).flatMap
    (fun f => fieldTypeRefs f ++ (fieldInstrs f).flatMap typeRefs) = [] := by
  have hc (s : String) : Target.preorderList ([.const (.i32 s)] : List Target.TInstr) =
      [.const (.i32 s)] := by with_unfolding_all rfl
  have ht (s : String) : typeRefs (.const (.i32 s)) = [] := by with_unfolding_all rfl
  simp [output, symbolic, MemPrefix.Site.out, MemGlobal.memory, List.flatMap_map, fieldTypeRefs,
    fieldTypeRefsRev, fieldTypeRefsLeaf, fieldInstrs, fieldInstrsRev, fieldInstrsLeaf, valRef,
    emptyMap, hc, ht]

private theorem synth (f : String → String) (d : Bool) : synthesizedFields f [] (output ms gs) d = [] := by
  unfold synthesizedFields
  rw [refs]
  simp [output, symbolic, MemPrefix.Site.out, MemGlobal.memory, List.flatMap_map, emptyMap,
    show HashOrder.foldOrder [] = [] from rfl]

private theorem order : reorderGuarded (output ms gs) = output ms gs := by
  have rows : (flattenGuarded (output ms gs) [] 0).1 = (output ms gs).map (fun f => ([], f)) := by
    induction ms with
    | nil => induction gs <;> simp_all [output, flattenGuarded, flattenGuardedField, symbolic]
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
      MemPrefix.Site.out, MemGlobal.memory, symbolic, Bool.false_eq_true, ↓reduceIte, acc]
  simp [reorderGuarded, test]

private def context (m : Module Loc) : FieldCtx :=
  let cfgOf := fun run => Elab.configWith (funcRefsOf run false) false
  let reuse := { Reuse.top m [] with visibleSigs := none }
  { types := tys, env0 := env ms, cfg := cfgOf m, cfgOf, lanes := lanesWith {},
    info := { typeInfo tys with remap := reuse.remap }, opts := {}, module_ := m,
    selection := fun _ => none, reuse }

private theorem lower (hv : ∀ s ∈ ms, s.key.1.Valid) :
    lowerModule (source ms gs) = .ok { fields := output ms gs } := by
  let m := source ms gs
  let C := context ms m
  obtain ⟨pre, hpre, _, _⟩ := pass ms gs {C with globalsOnly := true} (funcRefsOf m false) rfl rfl
  obtain ⟨st, hfin, hout, hname⟩ := pass ms gs
    {C with allDefined := pre.defined, allGlobals := pre.env.globals} (funcRefsOf m false) rfl rfl
  obtain ⟨hd, hu, hcompact, hf, hsi⟩ := declarations ms gs
  unfold lowerModule lowerModuleProv lowerModuleAll
  simp only [expanded, checked ms gs hv, flat, collect, okBind, hd, hu, hcompact, hsi, Check.checkFeatures,
    customDescriptorsOn, DeclaredFeatures.checkCompactImports, DeclaredFeatures.compactImportsOn,
    Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind, Option.map_none,
    Option.getD_none, List.reverse_nil, List.find?_nil]
  erw [hpre, okBind, hfin, okBind, hout, hname, refs]
  simp only [List.find?_nil, synth, hf, okBind, List.append_nil, order]
  rfl

public theorem located (mems : List Wasm.MemoryType) (cells : List Cell)
    (hv : ∀ mt ∈ mems, mt.Valid) (p : Module Loc) (hp : relocModule Loc.dummy p = ast mems cells) :
    lowerModule p = .ok (lowered mems cells) := by
  obtain ⟨ss, q, keys, rfl, hq⟩ := MemPrefix.splitLocated mems 0 _ p hp
  obtain ⟨ts, kt, rfl⟩ := sites cells.zipIdx q hq
  have hm : ss.map (fun s => s.key.1) = mems := by
    simpa [Function.comp_def] using congrArg (List.map Prod.fst) keys
  have valid : ∀ s ∈ ss, s.key.1.Valid := fun s hs =>
    hv _ (hm ▸ List.mem_map.mpr ⟨s, hs, rfl⟩)
  change lowerModule (source ss ts) = _
  rw [lower ss ts valid]
  simp [lowered, ← keys, ← kt, output, MemPrefix.Site.out, Function.comp_def]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations
