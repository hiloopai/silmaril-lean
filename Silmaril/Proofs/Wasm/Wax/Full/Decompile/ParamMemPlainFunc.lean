module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFunc.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLower.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms

/-! # Module compilation for ordered memories and a zero-parameter integer function

Relocation determines the structure of the fields. Lowering keeps their actual spans.
The same list of memory declarations indexes the elaboration and resolution environments. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFunc

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFunc

/-! ## Recover the type, memory fields and function at their original locations -/

private structure Row where
  mt : Wasm.MemoryType
  idx : Nat
  loc : Loc
  nameLoc : Loc
  ok : mt.Valid

private abbrev Field := Located (ModuleField Loc)
private abbrev Out := Target.Text.ModuleField
private def Row.name (m : Row) := Convert.memName m.idx
private def Row.addr (m : Row) := MemPlain.waxAddr m.mt.address
private def Row.lo (m : Row) := UInt64.ofNat m.mt.limits.min.val
private def Row.hi (m : Row) := m.mt.limits.max.map fun x => UInt64.ofNat x.val
private def Row.field (m : Row) : Field :=
  ⟨.memory ⟨m.name, m.nameLoc⟩ m.addr (some (m.lo, m.hi)) none false [] [], m.loc⟩
private def Row.out (m : Row) : Out := MemPlain.memOut m.name m.addr m.lo m.hi

private structure Site where
  loc : Loc
  id : Loc
  ty : Loc

private def sub (a : Wasm.AddrType) : SubType := ⟨.func (signature a), none, true, none, none⟩
private def typ (a : Wasm.AddrType) (l : Site) : Field :=
  ⟨.type_ [⟨(⟨"t_0", l.id⟩, sub a), l.ty⟩], l.loc⟩
private def fn (a : Wasm.AddrType) (l : Site) (i : Instr Loc) : Field :=
  ⟨.func ⟨"f_0", l.id⟩ (some ⟨"t_0", l.ty⟩) (some (signature a)) (none, [i]) [], l.loc⟩

private def fields (a : Wasm.AddrType) (l q : Site) (i : Instr Loc) (rs : List Row) : Module Loc :=
  typ a l :: (rs.map Row.field ++ [fn a q i])

private def tval (a : Wasm.AddrType) : Target.TValType := match a with | .i32 => .i32 | .i64 => .i64
private def tyOut (a : Wasm.AddrType) : Out :=
  .types #[(some "t_0", ⟨.func ⟨#[], #[tval a]⟩, none, true, none, none⟩)]
private def fnOut (a : Wasm.AddrType) (code : List Target.TInstr) : Out :=
  .func (some "f_0") (some (.id "t_0"), some ⟨#[], #[tval a]⟩) [] code [] none

private def lowered (a : Wasm.AddrType) (code : List Target.TInstr) (rs : List Row) : Target.Text.Module :=
  { fields := tyOut a :: (rs.map Row.out ++ [fnOut a code]) }

variable (a : Wasm.AddrType) (l q : Site) (i : Instr Loc) (rs : List Row)

private theorem typeName_zero : Convert.typeName 0 = "t_0" := by
  simp only [Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]
  rfl

private theorem funcName_zero : Convert.funcName 0 = "f_0" := by
  simp only [Convert.funcName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]
  rfl

private theorem sigAt {s : FuncType} (h : relocFuncType Loc.dummy s = signature a) : s = signature a := by
  obtain ⟨ps, rs⟩ := s
  simp [relocFuncType, signature] at h
  obtain ⟨rfl, h⟩ := h
  rcases rs with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> simp at h
  cases a <;> cases v <;> simp [relocValType, Convert.numType, Wasm.AddrType.intType] at h <;> rfl

private theorem typOf {f : Field} (h : relocLocatedField Loc.dummy f = typeDecl a) :
    ∃ l, f = typ a l := by
  obtain ⟨d, loc⟩ := f
  cases d <;> simp [relocLocatedField, relocField, typeDecl, Convert.L, Located.noLoc] at h
  rename_i xs
  rcases xs with _ | ⟨⟨⟨⟨n, nl⟩, ⟨c, st, b, g, d⟩⟩, tl⟩, _ | ⟨_, _⟩⟩ <;>
    simp [relocRecType, relocSubType, relocIdent, Convert.ident, Convert.L, Located.noLoc] at h
  cases c <;> simp [relocCompType] at h
  obtain ⟨rfl, hs, rfl, rfl, rfl, rfl⟩ := h
  rw [sigAt a hs, typeName_zero]
  exact ⟨⟨loc, nl, tl⟩, rfl⟩

private theorem fnOf (body : Instr Loc) {f : Field} (h : relocLocatedField Loc.dummy f = fnDecl a body) :
    ∃ q i, f = fn a q i ∧ relocInstr Loc.dummy i = body := by
  obtain ⟨d, loc⟩ := f
  cases d <;> simp [relocLocatedField, relocField, fnDecl, Convert.L, Located.noLoc] at h
  rename_i n ty s b attrs
  obtain ⟨nm, nl⟩ := n
  obtain ⟨lb, is⟩ := b
  cases ty <;> cases s <;> simp [relocIdent, Convert.ident, Convert.L, Located.noLoc] at h
  rename_i t sign
  obtain ⟨tn, tl⟩ := t
  obtain ⟨rfl, rfl, hs, ⟨rfl, hb⟩, rfl⟩ := h
  rw [sigAt a hs, typeName_zero]
  rw [funcName_zero]
  rcases is with _ | ⟨i, _ | ⟨_, _⟩⟩ <;> simp [relocInstrs] at hb
  exact ⟨⟨loc, nl, tl⟩, i, rfl, hb⟩

private theorem rowsOf (ms : List Wasm.MemoryType) (n : Nat) (hv : ∀ mt ∈ ms, mt.Valid)
    (body : Instr Loc) (fs : Module Loc)
    (h : relocLocatedFields Loc.dummy fs =
      (ms.zipIdx n).map (fun (mt, j) => Convert.memField {} j mt) ++ [fnDecl a body]) :
    ∃ rs : List Row, ∃ q i, fs = rs.map Row.field ++ [fn a q i] ∧
      rs.map (fun r => (r.mt, r.idx)) = ms.zipIdx n ∧ relocInstr Loc.dummy i = body := by
  induction ms generalizing n fs with
  | nil =>
    rcases fs with _ | ⟨f, _ | ⟨_, _⟩⟩ <;> simp [relocLocatedFields] at h
    obtain ⟨q, i, rfl, hi⟩ := fnOf a body h
    exact ⟨[], q, i, rfl, rfl, hi⟩
  | cons m ms ih =>
    cases fs <;> simp [relocLocatedFields] at h
    rename_i f fs
    have hf : relocModule Loc.dummy [f] = [MemPlain.memTarget (Convert.memName n)
        (MemPlain.waxAddr m.address) (UInt64.ofNat m.limits.min.val)
        (m.limits.max.map fun x => UInt64.ofNat x.val)] := by
      rw [relocModule, relocLocatedFields, h.1]; rfl
    obtain ⟨l, k, hk⟩ := MemPlain.memAstAt_of_reloc hf
    obtain ⟨rs, q, i, rfl, he, hi⟩ := ih (n + 1) (fun t hm => hv t (by simp [hm])) fs h.2
    refine ⟨⟨m, n, l, k, hv m (by simp)⟩ :: rs, q, i,?_, by simp [he], hi⟩
    exact congrArg (· :: _) (List.cons.inj hk).1

/-! ## Loops over the memory declarations -/

/-- Each memory takes a non-exiting step. The suffix runs from the accumulated state. -/
private theorem loop {α β : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (step : β → Row → β) (f : Row → α) (tail : List α) (z : β)
    (g : α → β → M (ForInStep β))
    (h : ∀ r b, g (f r) b = pure (.yield (step b r))) :
    forIn (rs.map f ++ tail) z g = forIn tail (rs.foldl step z) g := by
  induction rs generalizing z with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.cons_append, List.forIn_cons, h, pure_bind, ih, List.foldl_cons]

private theorem skip {α β : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (f : Row → α) (tail : List α) (z : β) (g : α → β → M (ForInStep β))
    (h : ∀ r b, g (f r) b = pure (.yield b)) :
    forIn (rs.map f ++ tail) z g = forIn tail z g := by
  rw [loop rs (fun b _ => b) _ _ _ _ h]; simp

private theorem okBind {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

open Lower

/-! ## Splice expansion, validation of the fields and binding collection -/

private def tys (a : Wasm.AddrType) := [("t_0", sub a), ("<string>", stringType)]
private def Row.binding (m : Row) : String × AddrType × Option Nat × Bool := (m.name, m.addr, none, false)
private def env (a : Wasm.AddrType) (rs : List Row) : Elab.ModuleEnv :=
  { types := tys a, functions := [("f_0", Lower.sigOf (signature a))],
    memories := rs.map Row.binding, recGroups := [["t_0"], ["<string>"]] }

private theorem emptyMap {α : Type} : rs.flatMap (fun _ => ([] : List α)) = [] := by
  induction rs <;> simp_all

private theorem expanded : expandSplices (fields a l q i rs) = .ok (fields a l q i rs) := by
  unfold expandSplices fields
  simp only [List.forIn_cons, typ, sub, List.forIn_nil, pure_bind, List.nil_append]
  rw [loop rs (fun (b : List (String × SubType) × Module Loc) m => (b.1, b.2 ++ [m.field]))]
  · have acc (z : List (String × SubType) × Module Loc) :
        (rs.foldl (fun b m => (b.1, b.2 ++ [m.field])) z).2 = z.2 ++ rs.map Row.field := by
      induction rs generalizing z <;> simp_all
    simp [fn, acc]; rfl
  · intros; rfl

private theorem flat : flattenConditionals (fields a l q i rs) = fields a l q i rs := by
  have acc (z : Module Loc) : flattenConditionalsRev (rs.map Row.field ++ [fn a q i]) z =
      (rs.map Row.field ++ [fn a q i]).reverse ++ z := by
    induction rs generalizing z <;>
      simp_all [flattenConditionalsRev, flattenConditionalsLocatedRev, flattenConditionalsFieldRev, Row.field, fn]
  simp [flattenConditionals, fields, flattenConditionalsRev, flattenConditionalsLocatedRev,
    flattenConditionalsFieldRev, typ, acc]

private theorem declarations :
    declaresCustomDescriptors (fields a l q i rs) = false ∧
    Check.usesCustomDescriptors (fields a l q i rs) = false ∧
    DeclaredFeatures.declares (fields a l q i rs) "compact-import-section" = false ∧
    featureAnnotations (fields a l q i rs) = .ok [] ∧
    Reuse.sigsOf (fields a l q i rs) = [] := by
  cases a <;> simp [fields, typ, sub, fn, signature, Convert.numType, Wasm.AddrType.intType,
    declaresCustomDescriptors, Check.usesCustomDescriptors, Check.funcUsesExact, Check.valUsesExact,
    DeclaredFeatures.declares, featureAnnotations, Reuse.sigsOf, List.flatMap_map, Row.field,
    Function.comp_def, emptyMap] <;> rfl

private theorem checkedNames : Check.checkTypeNames (fields a l q i rs) = .ok () := by
  unfold Check.checkTypeNames fields
  simp only [List.forIn_cons, typ, pure_bind]
  rw [skip rs] <;> try { intros; rfl }
  simp [List.filterMap_map, Function.comp_def, Row.field, fn, sub, Check.reservedTypeNames, signature,
    Check.checkUniqueParams]; rfl

private theorem checked : Check.checkModule (fields a l q i rs) = .ok () := by
  unfold Check.checkModule
  rw [checkedNames]
  simp [okBind, fields, Check.declaredSigs, List.flatMap_map, typ, fn, sub, Row.field,
    Check.checkUniqueParams, signature, Check.reservedTypeNames, emptyMap]
  rw [skip rs]
  · simp [Function.comp_def, Row.field]
    cases a <;> with_unfolding_all rfl
  · intro r b
    have hv := MemPlain.checkMemory_of_valid r.mt r.ok
    change Check.checkMemory r.addr (some (r.lo, r.hi)) none false = _ at hv
    simp [Row.field, hv, Check.checkAttrs, exports]; rfl

private theorem collect : collectEnv (fields a l q i rs) = .ok (tys a, env a rs) := by
  unfold collectEnv fields
  simp only [List.forIn_cons, typ, pure_bind, List.map_cons, List.map_nil, List.nil_append]
  rw [skip rs] <;> try { intros; rfl }
  simp only [List.forIn_cons, List.forIn_nil, fn, pure_bind]
  let step (s : List (String × SubType) × Elab.ModuleEnv) (m : Row) :=
    (s.1, { s.2 with memories := s.2.memories ++ [m.binding] })
  rw [loop rs step]
  · have acc (s : List (String × SubType) × Elab.ModuleEnv) :
        rs.foldl step s = (s.1, {s.2 with memories := s.2.memories ++ rs.map Row.binding}) := by
      induction rs generalizing s <;> simp_all [step]
    rw [acc]
    simp [Row.field, Function.comp_def]
    cases a <;> with_unfolding_all rfl
  · intro m s
    simp [Row.field, step, Row.binding]

/-! ## Both field passes through the function -/

private def state (C : FieldCtx) (E : Elab.ModuleEnv) (out : List Out) : FieldState :=
  { env := E, out, prov := out.map fun _ => .leaf C.run }

private theorem tyStep (C : FieldCtx) (E : Elab.ModuleEnv) :
    lowerLocatedRec (typ a l) {env := E} C = .ok (state C E [tyOut a]) := by
  cases a <;> with_unfolding_all rfl

private theorem memStep (C : FieldCtx) (E : Elab.ModuleEnv) (out : List Out) (m : Row) :
    lowerLocatedRec m.field (state C E out) C = .ok (state C E (out ++ [m.out])) := by
  simp [lowerLocatedRec, lowerField, Row.field, state, segmentFields, guardedExportFields,
    exports, Row.out, MemPlain.memOut]
  rw [List.replicate_succ']; rfl

private theorem memSteps (C : FieldCtx) (E : Elab.ModuleEnv) (out : List Out) (tail : Module Loc) :
    lowerFieldsRec (rs.map Row.field ++ tail) (state C E out) C =
      lowerFieldsRec tail (state C E (out ++ rs.map Row.out)) C := by
  induction rs generalizing out with
  | nil => simp
  | cons m rs ih =>
    simp only [List.map_cons, List.cons_append, lowerFieldsRec, memStep, okBind, ih, List.append_assoc,
      List.nil_append]

private theorem beforeFn (C : FieldCtx) (E : Elab.ModuleEnv) :
    lowerFields C (fields a l q i rs) {env := E} =
      lowerLocatedRec (fn a q i) (state C E (tyOut a :: rs.map Row.out)) C := by
  simp only [fields, lowerFields, lowerFieldsRec, tyStep, okBind, memSteps, List.singleton_append, bind_pure]

private theorem skipFn (C : FieldCtx) (E : Elab.ModuleEnv) (out : List Out) (hg : C.globalsOnly = true) :
    lowerLocatedRec (fn a q i) (state C E out) C = .ok (state C E out) := by
  simp [lowerLocatedRec, lowerField, fn, state, hg]; rfl

private theorem fnLower (code : List Target.TInstr) (L : GC.LEnv) (t : Typing) (y : TypedInstr)
    (hm : t.info.remap "t_0" = "t_0")
    (hy : ∀ st, ((lowerWith (lanesWith L) y).run t).run st = .ok (code, st)) :
    lowerFuncWith (lanesWith L) t ⟨"f_0", q.id⟩ (some ⟨"t_0", q.ty⟩) (some (signature a)) [y] [] =
      .ok (fnOut a code) := by
  simp [lowerFuncWith, hy, signature, index, hm, exports, fnOut]
  cases a <;> exact ⟨rfl, rfl⟩

private theorem fnStep (C : FieldCtx) (code : List Target.TInstr)
    (wax : Instr Loc) (ms : List Wasm.MemoryType)
    (hbody : Lowers ms a wax code) (hi : relocInstr Loc.dummy i = wax)
    (hb : (Elab.Memory.Env.ofModule (env a rs)).memories = bindings ms)
    (fr : List (String × String × Bool)) (L : GC.LEnv)
    (hc : C.cfg = Elab.configWith fr false) (hl : C.lanes = lanesWith L)
    (hg : C.globalsOnly = false) (ha : C.allGlobals = []) (ho : C.opts.owners = none)
    (hm : C.info.remap "t_0" = "t_0") :
    ∃ st, lowerLocatedRec (fn a q i) (state C (env a rs) (tyOut a :: rs.map Row.out)) C = .ok st ∧
      st.out = (lowered a code rs).fields ∧ st.name = none := by
  obtain ⟨y, t, he, hy⟩ := hbody i hi fr (env a rs) hb q.loc
  let T : Typing := ⟨t, {C.info with sideRemap := fun _ _ => none}⟩
  have hh := fnLower a q code L T y hm (hy L _)
  rw [← hc] at he
  rw [← hl] at hh
  simp only [lowerLocatedRec, lowerField, fn, state, hg, ha, ho, Bool.false_eq_true, ↓reduceIte,
    funcSigOf, okBind, pure_bind, List.filter_nil, List.append_nil,
    show (signature a).params = [] from rfl, List.map_nil, he, liftDiag, Except.mapError]
  unfold T at hh
  simp only [hh, okBind, guardedExportFields, startFields]
  simp [lowered, pure, Except.pure, okBind]

variable (code : List Target.TInstr) {ms : List Wasm.MemoryType} {body : List Target.BInstr}

/-! ## No extra types, declarations or field reordering -/

private theorem refs (hc : Resolves ms code body) :
    (lowered a code rs).fields.flatMap (fun f => fieldTypeRefs f ++ (fieldInstrs f).flatMap typeRefs) =
      ["t_0"] := by
  cases a <;> simp [lowered, tyOut, fnOut, Row.out, MemPlain.memOut, List.flatMap_map, fieldTypeRefs,
    fieldTypeRefsRev, fieldTypeRefsLeaf, fieldInstrs, fieldInstrsRev, fieldInstrsLeaf,
    tval, valRef, emptyMap, hc.preorder, hc.typeRefs]

private theorem plainName : "t_0".startsWith "<func:" = false := by
  rw [String.startsWith_string_eq_false_iff]; simp

private theorem synth (hc : Resolves ms code body) (f : String → String) (b : Bool) :
    synthesizedFields f [] (lowered a code rs).fields b = [] := by
  unfold synthesizedFields
  rw [refs a rs code hc]
  simp only [lowered, tyOut, fnOut, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
    Row.out, MemPlain.memOut, emptyMap, hc.preorder, hc.lowerRefFuncs, List.nil_append]
  simp [plainName, show ("t_0" == "<string>") = false by decide, show HashOrder.foldOrder [] = [] from rfl]

private theorem order : reorderGuarded (lowered a code rs).fields = (lowered a code rs).fields := by
  have rows : (flattenGuarded (rs.map Row.out ++ [fnOut a code]) [] 0).1 =
      rs.map (fun r => ([], r.out)) ++ [([], fnOut a code)] := by
    induction rs <;> simp_all [flattenGuarded, flattenGuardedField, fnOut, Row.out, MemPlain.memOut]
  have test : reorderGuardedNeeded (lowered a code rs).fields = false := by
    unfold reorderGuardedNeeded lowered
    simp only [flattenGuarded, tyOut, flattenGuardedField, rows, List.singleton_append]
    simp only [List.foldl_cons, List.foldl_append, List.foldl_map, isDefiningField, isImportField, Row.out,
      MemPlain.memOut, fnOut, Bool.false_eq_true, ↓reduceIte, List.foldl_nil]
    have acc (b : List Guard × Bool) : (rs.foldl (fun s _ => ([] :: s.1, s.2)) b).2 = b.2 := by
      clear rows
      induction rs generalizing b with
      | nil => rfl
      | cons m rs ih => exact ih ([] :: b.1, b.2)
    exact acc ([], false)
  simp [reorderGuarded, test]

private def context (m : Module Loc) (a : Wasm.AddrType) (rs : List Row) : FieldCtx :=
  let cfgOf := fun run => Elab.configWith (funcRefsOf run false) false
  let reuse := { Reuse.top m [] with visibleSigs := none }
  { types := tys a, env0 := env a rs, cfg := cfgOf m, cfgOf, lanes := lanesWith {},
    info := { typeInfo (tys a) with remap := reuse.remap }, opts := {}, module_ := m,
    selection := fun _ => none, reuse }

private theorem lower (wax : Instr Loc) (hbody : Lowers ms a wax code)
    (hi : relocInstr Loc.dummy i = wax) (hc : Resolves ms code body)
    (hr : rs.map (fun r => (r.mt, r.idx)) = ms.zipIdx) :
    lowerModule (fields a l q i rs) = .ok (lowered a code rs) := by
  have hb : (Elab.Memory.Env.ofModule (env a rs)).memories = bindings ms := by
    simp [env, Elab.Memory.Env.ofModule, bindings, ← hr, Row.binding, Row.name, Row.addr, Function.comp_def]
  let m := fields a l q i rs
  let C := context m a rs
  have hm : C.info.remap "t_0" = "t_0" := by simp [C, context, Reuse.remap, plainName]
  obtain ⟨st, hs, hout, hname⟩ := fnStep a q i rs C code wax ms hbody hi hb (funcRefsOf m false) {} rfl rfl rfl rfl rfl hm
  have hpre : lowerFields {C with globalsOnly := true} m {env := env a rs} =
      .ok (state C (env a rs) (tyOut a :: rs.map Row.out)) := by
    rw [show m = fields a l q i rs from rfl, beforeFn, skipFn _ _ _ _ _ _ rfl]; rfl
  have hfin : lowerFields C m {env := env a rs} = .ok st := by
    rw [show m = fields a l q i rs from rfl, beforeFn, hs]
  obtain ⟨hd, hu, hcompact, hf, hsi⟩ := declarations a l q i rs
  unfold lowerModule lowerModuleProv lowerModuleAll
  simp only [expanded, checked, flat, collect, okBind, hd, hu, hcompact, hsi, Check.checkFeatures,
    customDescriptorsOn, DeclaredFeatures.checkCompactImports, DeclaredFeatures.compactImportsOn,
    Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind, Option.map_none,
    Option.getD_none, List.reverse_nil, List.find?_nil]
  erw [hpre, okBind, hfin, okBind, hout, hname, refs a rs code hc]
  have sentinel : "t_0".startsWith "<rec-reuse:" = false := by
    rw [String.startsWith_string_eq_false_iff]; simp
  simp only [List.find?_cons, sentinel, List.find?_nil, synth a rs code hc, hf, okBind, List.append_nil, order]
  rfl

/-! ## Resolver preparation and index spaces -/

private theorem expandChecked (hc : Resolves ms code body) : SugarExpand.expandChecked (lowered a code rs) = .ok (lowered a code rs) := by
  have h : SugarExpand.check.checkFields (rs.map Row.out ++ [fnOut a code]) = .ok () := by
    induction rs <;> simp_all [SugarExpand.check.checkFields, SugarExpand.check.checkField,
      fnOut, Row.out, MemPlain.memOut, hc.checkSugar]
  simp only [SugarExpand.expandChecked, SugarExpand.check, lowered, SugarExpand.check.checkFields,
    tyOut, SugarExpand.check.checkField, pure_bind, h, okBind]
  simp [SugarExpand.expand, SugarExpand.field, fnOut, Row.out, MemPlain.memOut, hc.sugar, Function.comp_def]
  rfl

private theorem prepared (hc : Resolves ms code body) :
    Resolve.prepared {} (lowered a code rs) = lowered a code rs := by
  unfold Resolve.prepared Resolve.declareRefs
  simp [lowered, tyOut, Row.out, MemPlain.memOut, fnOut, Resolve.fieldImports]
  rw [skip rs] <;> try { intros; rfl }
  simp [hc.refFuncs]

private def renv (rs : List Row) : Resolve.Env :=
  { types := #[some "t_0"], funcs := #[some "f_0"], memories := (rs.map fun r => some r.name).toArray }

private theorem spaces : Resolve.spaces (lowered a code rs).fields = .ok (renv rs) := by
  let step (s : Resolve.Env) (r : Row) := {s with memories := s.memories.push (some r.name)}
  have acc (s : Resolve.Env) : rs.foldl step s =
      {s with memories := s.memories ++ (rs.map fun r => some r.name).toArray} := by
    induction rs generalizing s with
    | nil => simp
    | cons r rs ih =>
      rw [List.foldl_cons, ih]
      simp [step]
  unfold Resolve.spaces lowered
  simp only [List.forIn_cons, tyOut, Resolve.fieldImports, List.forIn_nil, pure_bind]
  rw [loop rs step]
  · rw [acc]; simp [renv, fnOut]; rfl
  · intros; rfl

private def ft (a : Wasm.AddrType) : Target.BFuncType :=
  ⟨#[], #[match a with | .i32 => .i32 | .i64 => .i64]⟩

private theorem explicit :
    Resolve.explicitTypes (renv rs) (lowered a code rs).fields =
      .ok ((payload [] a []).types, [(0, ft a)], [(0, ft a)]) := by
  unfold Resolve.explicitTypes lowered
  simp only [List.forIn_cons]
  conv =>
    pattern forIn (rs.map Row.out ++ _) _ _
    tactic => rw [skip rs]; intros; rfl
  cases a <;> with_unfolding_all rfl

private theorem memLimits (r : Row) : limitsOf r.addr (some (r.lo, r.hi)) none false = Bridge.toTargetMem r.mt := by
  simp [limitsOf, Row.addr, Row.lo, Row.hi, Bridge.toTargetMem, Bridge.toTargetLimits, Function.comp_def]
  cases r.mt.address <;> rfl

private theorem noStart :
    (lowered a code rs).fields.findSome? (fun | .start f => some f | _ => none) = none := by
  induction rs <;> simp_all [lowered, tyOut, Row.out, MemPlain.memOut, fnOut, List.findSome?]

private theorem foldFirst {α β : Type} (g : β → β) (z : α × β) :
    (rs.foldl (fun s _ => (s.1, g s.2)) z).1 = z.1 := by
  induction rs generalizing z with
  | nil => rfl
  | cons r rs ih => exact ih (z.1, g z.2)

private theorem resolve (hc : Resolves ms code body)
    (hr : rs.map (fun r => (r.mt, r.idx)) = ms.zipIdx) :
    (Resolve.module_ {} (lowered a code rs)).map (·.payload) = .ok (payload ms a body) := by
  have hs : (renv rs).memories = space ms := by
    simp [renv, space, bindings, ← hr, Row.name, Function.comp_def]
  have hms : rs.map Row.mt = ms := by
    simpa [Function.comp_def] using congrArg (List.map Prod.fst) hr
  have hbody := hc.resolve {renv rs with funcTypes := [(0, ft a)], locals := #[]} hs []
  unfold Resolve.module_
  simp only [expandChecked a rs code hc, okBind, prepared a rs code hc, spaces, explicit]
  erw [noStart a rs code]
  simp only [lowered, tyOut, fnOut, Resolve.funcDecls, List.flatMap_cons, List.flatMap_append,
    List.flatMap_map, List.flatMap_nil, List.filterMap_cons, List.filterMap_append, List.filterMap_map,
    Function.comp_def, Row.out, MemPlain.memOut, memLimits, emptyMap, List.filterMap_nil, List.nil_append]
  have hn {α : Type} : rs.filterMap (fun _ => (none : Option α)) = [] := by simp
  have hm : rs.filterMap (fun r => some (Bridge.toTargetMem r.mt)) = ms.map Bridge.toTargetMem := by
    rw [← hms]; simp [Function.comp_def]
  simp only [hn, hm, List.append_nil, List.nil_append, List.zipIdx_cons, List.zipIdx_nil,
    List.forIn_cons, List.forIn_nil, List.replicate_zero, List.map_nil, List.mapM_nil, pure_bind,
    Resolve.fieldImports, hbody, hc.detach, hc.labels]
  -- Memories increment the export and data counters but add no exports or data.
  -- They leave the intervening element pass unchanged.
  conv =>
    pattern forIn (rs.map Row.out ++ _) _ _
    tactic =>
      rw [loop rs (fun (s : List Target.Export × List (Target.ExternKind × Nat)) _ =>
        (s.1, Resolve.bump s.2 .memory))]
      intros; rfl
  conv =>
    pattern forIn (rs.map Row.out ++ _) _ _
    tactic => rw [skip rs]; intros; rfl
  conv =>
    pattern forIn (rs.map Row.out ++ _) _ _
    tactic =>
      rw [loop rs (fun (s : List Target.Data × Nat) _ => (s.1, s.2 + 1))]
      intros; rfl
  simp only [List.forIn_cons, List.forIn_nil, pure_bind, foldFirst rs (fun cs => Resolve.bump cs .memory),
    foldFirst rs (fun n : Nat => n + 1)]
  cases a <;> with_unfolding_all rfl

private theorem memProjection (ms : List Wasm.MemoryType) :
    Bridge.mapRes Bridge.toCoreMem (ms.map Bridge.toTargetMem) = .ok ms := by
  induction ms with
  | nil => rfl
  | cons t ts ih =>
    have h : Bridge.toCoreMem (Bridge.toTargetMem t) = .ok t := by
      unfold Bridge.toCoreMem Bridge.toTargetMem
      rw [Bridge.toCoreLimits_eq_ok.mpr rfl]; rfl
    rw [List.map_cons, Bridge.mapRes, h, ih]; rfl

public theorem project (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (body : List Target.BInstr)
    (code : Wasm.Expr) (h : Bridge.toCoreInstrs body = .ok code) :
    Bridge.toCoreModule (payload ms a body) =
      .ok (core ms a code, Bridge.Layout.plain (core ms a code)) := by
  simp only [Bridge.toCoreModule, payload, Bridge.toCoreFuncs, h, memProjection]
  cases a <;> with_unfolding_all rfl

public theorem located (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (wax : Instr Loc)
    (symbolic : List Target.TInstr) (body : List Target.BInstr) (code : Wasm.Expr)
    (hv : ∀ mt ∈ ms, mt.Valid) (hl : Lowers ms a wax symbolic)
    (hr : Resolves ms symbolic body) (hb : Bridge.toCoreInstrs body = .ok code)
    (p : Module Loc) (hp : relocModule Loc.dummy p = ast ms a wax) :
    ∃ t o, Lower.lowerModule p = .ok t ∧ Resolve.module_ {} t = .ok o ∧
      o.payload = payload ms a body ∧ RoundTrip.compileCore p = .ok (core ms a code) := by
  cases p <;> simp only [relocModule, relocLocatedFields, ast, List.cons_append,
    List.nil_append, List.cons.injEq, reduceCtorEq] at hp
  rename_i f fs
  obtain ⟨l, rfl⟩ := typOf a hp.1
  obtain ⟨rs, q, i, rfl, hrows, hi⟩ := rowsOf a ms 0 hv wax fs hp.2
  have hlow := lower a l q i rs symbolic wax hl hi hr hrows
  have hres := resolve a rs symbolic hr hrows
  cases ho : Resolve.module_ {} (lowered a symbolic rs) with
  | error msg => simp [ho, Except.map] at hres
  | ok o =>
    have h : o.payload = payload ms a body := by simpa [ho, Except.map] using hres
    refine ⟨_, o, hlow, ho, h, ?_⟩
    change RoundTrip.compileCore (fields a l q i rs) = _
    simp only [RoundTrip.compileCore, hlow, okBind, ho, h, project ms a body code hb]
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFunc
