module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLower.Thms

/-! # Module compilation for the indexed memory size and growth family

Relocation determines the structure of the fields. Their source locations are kept
throughout lowering. The same list of located memory declarations indexes both
the typing environment and the resolver's memory space. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrowCompile

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow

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
private def fnOut (a : Wasm.AddrType) (e : Chain) : Out :=
  .func (some "f_0") (some (.id "t_0"), some ⟨#[], #[tval a]⟩) [] (symbolic e) [] none
private def lowered (a : Wasm.AddrType) (e : Chain) (rs : List Row) : Target.Text.Module :=
  { fields := tyOut a :: (rs.map Row.out ++ [fnOut a e]) }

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

private theorem fnOf (e : Chain) {f : Field} (h : relocLocatedField Loc.dummy f = fnDecl a e) :
    ∃ q i, f = fn a q i ∧ relocInstr Loc.dummy i = e.wax := by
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
    (e : Chain) (fs : Module Loc)
    (h : relocLocatedFields Loc.dummy fs =
      (ms.zipIdx n).map (fun (mt, j) => Convert.memField {} j mt) ++ [fnDecl a e]) :
    ∃ rs : List Row, ∃ q i, fs = rs.map Row.field ++ [fn a q i] ∧
      rs.map (fun r => (r.mt, r.idx)) = ms.zipIdx n ∧ relocInstr Loc.dummy i = e.wax := by
  induction ms generalizing n fs with
  | nil =>
    rcases fs with _ | ⟨f, _ | ⟨_, _⟩⟩ <;> simp [relocLocatedFields] at h
    obtain ⟨q, i, rfl, hi⟩ := fnOf a e h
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

private theorem fnLower (e : Chain) (L : GC.LEnv) (t : Typing) (y : TypedInstr)
    (hm : t.info.remap "t_0" = "t_0") (hy : lowerWith (lanesWith L) y = pure (symbolic e)) :
    lowerFuncWith (lanesWith L) t ⟨"f_0", q.id⟩ (some ⟨"t_0", q.ty⟩) (some (signature a)) [y] [] =
      .ok (fnOut a e) := by
  simp [lowerFuncWith, hy, signature, index, hm, exports, fnOut]
  cases a <;> with_unfolding_all rfl

private theorem fnStep (C : FieldCtx) (e : Chain) (ms : List Wasm.MemoryType)
    (ht : e.Typed ms a) (hi : relocInstr Loc.dummy i = e.wax)
    (hb : (Elab.Memory.Env.ofModule (env a rs)).memories = bindings ms)
    (fr : List (String × String × Bool)) (cd : Bool) (L : GC.LEnv)
    (hc : C.cfg = Elab.configWith fr cd) (hl : C.lanes = lanesWith L)
    (hg : C.globalsOnly = false) (ha : C.allGlobals = []) (ho : C.opts.owners = none)
    (hm : C.info.remap "t_0" = "t_0") :
    ∃ st, lowerLocatedRec (fn a q i) (state C (env a rs) (tyOut a :: rs.map Row.out)) C = .ok st ∧
      st.out = (lowered a e rs).fields ∧ st.name = none := by
  obtain ⟨y, t, he, hy⟩ := located_function ms a e ht i hi fr cd (env a rs) hb q.loc
  let T : Typing := ⟨t, {C.info with sideRemap := fun _ _ => none}⟩
  have hh := fnLower a q e L T y hm (hy L)
  rw [← hc] at he
  rw [← hl] at hh
  simp only [lowerLocatedRec, lowerField, fn, state, hg, ha, ho, Bool.false_eq_true, ↓reduceIte,
    funcSigOf, okBind, pure_bind, List.filter_nil, List.append_nil,
    show (signature a).params = [] from rfl, List.map_nil, he, liftDiag, Except.mapError]
  unfold T at hh
  simp only [hh, okBind, guardedExportFields, startFields]
  simp [lowered, pure, Except.pure, okBind]

variable (e : Chain)

/-! ## No extra types, declarations or field reordering -/

private theorem preorder : Target.preorderList (symbolic e) = symbolic e := by
  have app (xs ys : List Target.TInstr) :
      Target.preorderList (xs ++ ys) = Target.preorderList xs ++ Target.preorderList ys := by
    induction xs <;> simp_all [Target.preorderList]
  induction e <;> simp_all [symbolic, Target.preorderList, Target.Instr.preorder]

private theorem noRefs : (symbolic e).flatMap typeRefs = [] ∧ refFuncs (symbolic e) = [] := by
  unfold refFuncs
  induction e <;> simp_all [symbolic, typeRefs]

private theorem refs :
    (lowered a e rs).fields.flatMap (fun f => fieldTypeRefs f ++ (fieldInstrs f).flatMap typeRefs) =
      ["t_0"] := by
  cases a <;> simp [lowered, tyOut, fnOut, Row.out, MemPlain.memOut, List.flatMap_map, fieldTypeRefs,
    fieldTypeRefsRev, fieldTypeRefsLeaf, fieldInstrs, fieldInstrsRev, fieldInstrsLeaf,
    tval, valRef, emptyMap, preorder, noRefs]

private theorem plainName : "t_0".startsWith "<func:" = false := by
  rw [String.startsWith_string_eq_false_iff]; simp

private theorem synth (f : String → String) (b : Bool) :
    synthesizedFields f [] (lowered a e rs).fields b = [] := by
  unfold synthesizedFields
  rw [refs]
  simp only [lowered, tyOut, fnOut, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
    Row.out, MemPlain.memOut, emptyMap, preorder, (noRefs e).2, List.nil_append]
  simp [plainName, show ("t_0" == "<string>") = false by decide, show HashOrder.foldOrder [] = [] from rfl]

private theorem order : reorderGuarded (lowered a e rs).fields = (lowered a e rs).fields := by
  have rows : (flattenGuarded (rs.map Row.out ++ [fnOut a e]) [] 0).1 =
      rs.map (fun r => ([], r.out)) ++ [([], fnOut a e)] := by
    induction rs <;> simp_all [flattenGuarded, flattenGuardedField, fnOut, Row.out, MemPlain.memOut]
  have test : reorderGuardedNeeded (lowered a e rs).fields = false := by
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

private theorem lower (ms : List Wasm.MemoryType) (ht : e.Typed ms a) (hi : relocInstr Loc.dummy i = e.wax)
    (hr : rs.map (fun r => (r.mt, r.idx)) = ms.zipIdx) :
    lowerModule (fields a l q i rs) = .ok (lowered a e rs) := by
  have hb : (Elab.Memory.Env.ofModule (env a rs)).memories = bindings ms := by
    simp [env, Elab.Memory.Env.ofModule, bindings, ← hr, Row.binding, Row.name, Row.addr, Function.comp_def]
  let m := fields a l q i rs
  let C := context m a rs
  have hm : C.info.remap "t_0" = "t_0" := by simp [C, context, Reuse.remap, plainName]
  obtain ⟨st, hs, hout, hname⟩ := fnStep a q i rs C e ms ht hi hb (funcRefsOf m false) false {} rfl rfl rfl rfl rfl hm
  have hpre : lowerFields {C with globalsOnly := true} m {env := env a rs} =
      .ok (state C (env a rs) (tyOut a :: rs.map Row.out)) := by
    rw [show m = fields a l q i rs from rfl, beforeFn, skipFn _ _ _ _ _ _ rfl]; rfl
  have hfin : lowerFields C m {env := env a rs} = .ok st := by
    rw [show m = fields a l q i rs from rfl, beforeFn, hs]
  obtain ⟨hd, hu, hc, hf, hsi⟩ := declarations a l q i rs
  unfold lowerModule lowerModuleProv lowerModuleAll
  simp only [expanded, checked, flat, collect, okBind, hd, hu, hc, hsi, Check.checkFeatures,
    customDescriptorsOn, DeclaredFeatures.checkCompactImports, DeclaredFeatures.compactImportsOn,
    Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind, Option.map_none,
    Option.getD_none, List.reverse_nil, List.find?_nil]
  erw [hpre, okBind, hfin, okBind, hout, hname, refs]
  have sentinel : "t_0".startsWith "<rec-reuse:" = false := by
    rw [String.startsWith_string_eq_false_iff]; simp
  simp only [List.find?_cons, sentinel, List.find?_nil, synth, hf, okBind, List.append_nil, order]
  rfl

/-! ## Resolver preparation and index spaces -/

private theorem sugar : SugarExpand.instrs (symbolic e) = symbolic e ∧
    SugarExpand.checkInstrs (symbolic e) = .ok () := by
  have app (xs ys : List Target.TInstr) :
      SugarExpand.instrs (xs ++ ys) = SugarExpand.instrs xs ++ SugarExpand.instrs ys ∧
      SugarExpand.checkInstrs (xs ++ ys) = (SugarExpand.checkInstrs xs >>= fun _ => SugarExpand.checkInstrs ys) := by
    induction xs <;> simp_all [SugarExpand.instrs, SugarExpand.checkInstrs, bind_assoc]
  induction e <;> simp_all [symbolic, SugarExpand.instrs, SugarExpand.instr,
    SugarExpand.checkInstrs, SugarExpand.checkInstr]
  rfl

private theorem expandChecked : SugarExpand.expandChecked (lowered a e rs) = .ok (lowered a e rs) := by
  have h : SugarExpand.check.checkFields (rs.map Row.out ++ [fnOut a e]) = .ok () := by
    induction rs <;> simp_all [SugarExpand.check.checkFields, SugarExpand.check.checkField,
      fnOut, Row.out, MemPlain.memOut, sugar]
  simp only [SugarExpand.expandChecked, SugarExpand.check, lowered, SugarExpand.check.checkFields,
    tyOut, SugarExpand.check.checkField, pure_bind, h, okBind]
  simp [SugarExpand.expand, SugarExpand.field, fnOut, Row.out, MemPlain.memOut, sugar, Function.comp_def]
  rfl

private theorem prepared : Resolve.prepared {} (lowered a e rs) = lowered a e rs := by
  have ref : Resolve.refFuncs (symbolic e) = [] := by
    rw [Resolve.refFuncs, preorder]
    induction e <;> simp_all [symbolic]
  unfold Resolve.prepared Resolve.declareRefs
  simp [lowered, tyOut, Row.out, MemPlain.memOut, fnOut, Resolve.fieldImports]
  rw [skip rs] <;> try { intros; rfl }
  simp [ref]

private def renv (rs : List Row) : Resolve.Env :=
  { types := #[some "t_0"], funcs := #[some "f_0"], memories := (rs.map fun r => some r.name).toArray }

private theorem spaces : Resolve.spaces (lowered a e rs).fields = .ok (renv rs) := by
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
    Resolve.explicitTypes (renv rs) (lowered a e rs).fields =
      .ok ((payload [] a []).types, [(0, ft a)], [(0, ft a)]) := by
  unfold Resolve.explicitTypes lowered
  simp only [List.forIn_cons]
  conv =>
    pattern forIn (rs.map Row.out ++ _) _ _
    tactic => rw [skip rs]; intros; rfl
  cases a <;> with_unfolding_all rfl

/-! ## Resolution keeps the original body and limits -/

private theorem detach : Target.detachHints (resolved e) = (resolved e, []) := by
  have acc (xs : List Target.BInstr) (n : Nat) :
      Target.detachList (resolved e ++ xs) n =
        let z := Target.detachList xs (n + (resolved e).length)
        (resolved e ++ z.1, z.2) := by
    induction e generalizing n xs with
    | size x => simp [resolved, Target.detachList, Target.detachInstr]
    | grow x d ih =>
      simp only [resolved, List.append_assoc, ih]
      simp [Target.detachList, Target.detachInstr, Nat.add_assoc]
  simpa [Target.detachHints, Target.detachList] using congrArg (fun z => (z.1, z.2.2)) (acc [] 0)

private theorem memLimits (r : Row) : limitsOf r.addr (some (r.lo, r.hi)) none false = Bridge.toTargetMem r.mt := by
  simp [limitsOf, Row.addr, Row.lo, Row.hi, Bridge.toTargetMem, Bridge.toTargetLimits, Function.comp_def]
  cases r.mt.address <;> rfl

private theorem labels : Resolve.labelNames (symbolic e) = [] := by
  have aux (f : Target.TInstr → Option (Option String))
      (hs : ∀ x, f (.memorySize x) = none) (hg : ∀ x, f (.memoryGrow x) = none) :
      (symbolic e).filterMap f = [] := by
    induction e <;> simp_all [symbolic]
  unfold Resolve.labelNames
  rw [preorder, aux] <;> intros <;> rfl

private theorem noStart :
    (lowered a e rs).fields.findSome? (fun | .start f => some f | _ => none) = none := by
  induction rs <;> simp_all [lowered, tyOut, Row.out, MemPlain.memOut, fnOut, List.findSome?]

private theorem foldFirst {α β : Type} (g : β → β) (z : α × β) :
    (rs.foldl (fun s _ => (s.1, g s.2)) z).1 = z.1 := by
  induction rs generalizing z with
  | nil => rfl
  | cons r rs ih => exact ih (z.1, g z.2)

private theorem resolve (ms : List Wasm.MemoryType) (ht : e.Typed ms a)
    (hr : rs.map (fun r => (r.mt, r.idx)) = ms.zipIdx) :
    (Resolve.module_ {} (lowered a e rs)).map (·.payload) = .ok (payload ms a (resolved e)) := by
  have hs : (renv rs).memories = space ms := by
    simp [renv, space, bindings, ← hr, Row.name, Function.comp_def]
  have hms : rs.map Row.mt = ms := by
    simpa [Function.comp_def] using congrArg (List.map Prod.fst) hr
  have body := resolve_body ms a e ht {renv rs with funcTypes := [(0, ft a)], locals := #[]} hs []
  unfold Resolve.module_
  simp only [expandChecked, okBind, prepared, spaces, explicit]
  erw [noStart a rs e]
  simp only [lowered, tyOut, fnOut, Resolve.funcDecls, List.flatMap_cons, List.flatMap_append,
    List.flatMap_map, List.flatMap_nil, List.filterMap_cons, List.filterMap_append, List.filterMap_map,
    Function.comp_def, Row.out, MemPlain.memOut, memLimits, emptyMap, List.filterMap_nil, List.nil_append]
  have hn {α : Type} : rs.filterMap (fun _ => (none : Option α)) = [] := by simp
  have hm : rs.filterMap (fun r => some (Bridge.toTargetMem r.mt)) = ms.map Bridge.toTargetMem := by
    rw [← hms]; simp [Function.comp_def]
  simp only [hn, hm, List.append_nil, List.nil_append, List.zipIdx_cons, List.zipIdx_nil,
    List.forIn_cons, List.forIn_nil, List.replicate_zero, List.map_nil, List.mapM_nil, pure_bind,
    Resolve.fieldImports, body, detach, labels]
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

/-! ## Projection and the byte entry point -/

public theorem located (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) (p : Module Loc)
    (hp : relocModule Loc.dummy p = ast ms a e) :
    ∃ t o, Lower.lowerModule p = .ok t ∧ Resolve.module_ {} t = .ok o ∧
      o.payload = payload ms a (resolved e) ∧ RoundTrip.compileCore p = .ok (core ms a e) := by
  cases p <;> simp only [relocModule, relocLocatedFields, ast, List.cons_append,
    List.nil_append, List.cons.injEq, reduceCtorEq] at hp
  rename_i f fs
  obtain ⟨l, rfl⟩ := typOf a hp.1
  obtain ⟨rs, q, i, rfl, hr, hi⟩ := rowsOf a ms 0 hv e fs hp.2
  have hl := lower a l q i rs e ms ht hi hr
  have hres := resolve a rs e ms ht hr
  cases ho : Resolve.module_ {} (lowered a e rs) with
  | error msg => simp [ho, Except.map] at hres
  | ok o =>
    have h : o.payload = payload ms a (resolved e) := by simpa [ho, Except.map] using hres
    refine ⟨_, o, hl, ho, h, ?_⟩
    change RoundTrip.compileCore (fields a l q i rs) = _
    simp only [RoundTrip.compileCore, hl, okBind, ho, h, (project_resolved ms a e).1]
    rfl

public theorem normalized (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) (bound : Fits ms e)
    (b : ByteArray) (hb : Wasm.Binary.Core.Decode.decodeModule b = .ok (core ms a e)) :
    ∃ p, Convert.decompileBytes b = .ok (ast ms a e) ∧
      Render.render (ast ms a e) = .ok (source ms a e) ∧
      parseString (source ms a e) = .ok p ∧ RoundTrip.compileCore p = .ok (core ms a e) ∧
      (RoundTrip.compileCore p >>= Wasm.Binaryen.Exe.encodeModule?) = .ok (fileBytes ms a e) ∧
      Wasm.Binary.Core.canonical? b = some (fileBytes ms a e) := by
  obtain ⟨p, _, hr, hp, hloc, read⟩ := MemSizeGrowParse.source_prefix ms a e hv ht
  obtain ⟨_, _, _, _, _, hc⟩ := located ms a e hv ht p hloc
  obtain ⟨hw, _, _, _, _, hall⟩ := bytes_output ms a e hv ht bound
  exact ⟨p, read b hb, hr, hp, hc, by rw [hc]; exact hw, (hall b hb).2⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrowCompile
