module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFieldReloc
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLex
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesParse.Thms

@[expose] public section

/-! # Proofs: the located `ktreesAst`-profile module and the lowering driver's prefix

* Relocation inversion: `ktypeAt_of_reloc` and `kfnAt_of_reloc` field by field, with
  `fields_of_reloc` and `ktreesAstAt_of_reloc` for the module. They use `ConstReloc.string_inv`
  for the export value.
* The driver prefix on `ktreesAstAt`, at every location and for every body:
  - `expandSplices_at`;
  - `hasConditionalField_at` and the two flattenings;
  - `collectEnv_at`;
  - `checkTypeNames_at` and `checkModule_at`.
  Each loop over the function fields becomes a fold (`List.forIn_pure_yield_eq_foldl`) with a
  closed form (`foldl_functions`, `foldl_fst_append`, `foldl_keep`). The two type fields are
  evaluated.
* `exports_kfnAt`: the export attribute decodes to the name, via `fromUTF8?_toUTF8_toList`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## Relocation inversion, field by field -/

theorem ident_inv {x : Ident} {s : String} (h : relocIdent Loc.dummy x = Convert.ident s) :
    x = ⟨s, x.loc⟩ := by
  obtain ⟨d, l⟩ := x
  simp only [relocIdent, Convert.ident, Convert.L, Located.noLoc, Located.mk.injEq] at h
  simp [h.1]

theorem valType_num {v : ValType} {t : Silmaril.Wasm.IntType}
    (h : relocValType Loc.dummy v = Convert.numType (.int t)) : v = Convert.numType (.int t) := by
  cases t <;> cases v <;> simp_all [relocValType, Convert.numType]

theorem ktypeAt_of_reloc (t : Silmaril.Wasm.IntType) (f : Located (ModuleField Loc))
    (hf : relocLocatedField Loc.dummy f = binTypeField t) : ∃ L, f = ktypeAt t L := by
  obtain ⟨d, floc⟩ := f
  simp only [relocLocatedField, binTypeField, Convert.L, Located.noLoc, Located.mk.injEq] at hf
  obtain ⟨hd, -⟩ := hf
  cases d <;> simp only [relocField, reduceCtorEq, ModuleField.type_.injEq] at hd
  rename_i r
  rcases r with _ | ⟨⟨⟨x, ⟨ty, sup, fin, desc, descr⟩⟩, le⟩, _ | _⟩ <;>
    simp [relocRecType] at hd
  obtain ⟨hx, hs⟩ := hd
  have hx' := ident_inv (s := Convert.typeName (tyNum t)) (by simpa [Convert.ident, Convert.L,
    Located.noLoc] using hx)
  simp only [relocSubType, SubType.mk.injEq] at hs
  obtain ⟨hty, hsup, hfin, hdesc, hdescr⟩ := hs
  cases sup <;> simp at hsup
  cases desc <;> simp at hdesc
  cases descr <;> simp at hdescr
  subst hfin
  cases ty <;> simp only [relocCompType, reduceCtorEq, CompType.func.injEq] at hty
  rename_i s
  obtain ⟨ps, rs⟩ := s
  simp only [relocFuncType, FuncType.mk.injEq] at hty
  obtain ⟨hp, hr⟩ := hty
  rcases ps with _ | ⟨⟨⟨o0, v0⟩, l0⟩, _ | ⟨⟨⟨o1, v1⟩, l1⟩, _ | _⟩⟩ <;> simp at hp
  rcases rs with _ | ⟨r0, _ | _⟩ <;> simp at hr
  cases o0 <;> cases o1 <;> simp at hp
  obtain ⟨h0, h1⟩ := hp
  refine ⟨⟨floc, le, x.loc, l0, l1⟩, ?_⟩
  rw [hx', valType_num h0, valType_num h1, valType_num hr]
  rfl

theorem kfnAt_of_reloc (i : Nat) (t : Silmaril.Wasm.IntType) (c : KTree t) (name : String)
    (f : Located (ModuleField Loc))
    (hf : relocLocatedField Loc.dummy f = ktreeFnField i ⟨t, c⟩ name) :
    ∃ L, f = kfnAt i ⟨t, c⟩ name L ∧ relocInstrs Loc.dummy L.body = [c.wax] := by
  obtain ⟨d, floc⟩ := f
  simp only [relocLocatedField, ktreeFnField, Convert.L, Located.noLoc, Located.mk.injEq] at hf
  obtain ⟨hd, -⟩ := hf
  cases d <;> simp only [relocField, reduceCtorEq] at hd
  rename_i x ty s body as
  obtain ⟨lb, bs⟩ := body
  simp only [ModuleField.func.injEq, Prod.mk.injEq] at hd
  obtain ⟨hx, hty, hs, ⟨hlb, hbs⟩, has⟩ := hd
  have hx' := ident_inv hx
  cases ty <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hty
  rename_i ty
  have hty' := ident_inv hty
  cases s <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hs
  rename_i s
  cases lb <;> simp only [Option.map, reduceCtorEq] at hlb
  obtain ⟨ps, rs⟩ := s
  simp only [relocFuncType, FuncType.mk.injEq] at hs
  obtain ⟨hp, hr⟩ := hs
  rcases ps with _ | ⟨⟨⟨o0, v0⟩, l0⟩, _ | ⟨⟨⟨o1, v1⟩, l1⟩, _ | _⟩⟩ <;> simp at hp
  rcases rs with _ | ⟨r0, _ | _⟩ <;> simp at hr
  cases o0 <;> cases o1 <;> simp at hp
  rename_i x0 x1
  obtain ⟨⟨h00, h01⟩, h10, h11⟩ := hp
  have hx0 := ident_inv (s := Convert.localName 0) (by simpa [Convert.ident, Convert.L,
    Located.noLoc] using h00)
  have hx1 := ident_inv (s := Convert.localName 1) (by simpa [Convert.ident, Convert.L,
    Located.noLoc] using h10)
  rcases as with _ | ⟨⟨an, av, ag, asp⟩, _ | _⟩ <;> simp [Convert.stringAttr] at has
  simp only [relocAttribute, Attribute.mk.injEq] at has
  obtain ⟨han, hav, hag, -⟩ := has
  subst han
  cases ag <;> simp at hag
  cases av <;> simp [relocOptInstr] at hav
  rename_i v
  obtain ⟨lv, rfl⟩ := ConstReloc.string_inv (l' := Loc.dummy)
    (by simpa [Convert.mk, Instr.noLoc, Instr.ofDesc] using hav)
  refine ⟨⟨floc, x.loc, ty.loc, x0.loc, x1.loc, l0, l1, lv, asp, bs⟩, ?_, hbs⟩
  rw [hx', hty', hx0, hx1, valType_num h01, valType_num h11, valType_num hr]
  rfl

/-! ## Relocation inversion, the module -/

theorem fields_of_reloc : ∀ (fs : List (String × KFn)) (k : Nat)
    (ps : List (Located (ModuleField Loc))),
    relocLocatedFields Loc.dummy ps = (fs.zipIdx k).map (fun x => ktreeFnField x.2 x.1.2 x.1.1) →
    ∃ Ls : List KFnLocs,
      ps = ((fs.zipIdx k).zip Ls).map (fun y => kfnAt y.1.2 y.1.1.2 y.1.1.1 y.2) ∧
      Ls.length = fs.length ∧ BodiesOk fs Ls
  | [], k, ps, h => by
    cases ps with
    | nil => exact ⟨[], rfl, rfl, by simp [BodiesOk]⟩
    | cons p ps => simp [relocLocatedFields] at h
  | (name, ⟨t, c⟩) :: fs, k, ps, h => by
    cases ps with
    | nil => simp [relocLocatedFields] at h
    | cons p ps =>
      simp only [relocLocatedFields, List.zipIdx_cons, List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨L, rfl, hL⟩ := kfnAt_of_reloc k t c name p h1
      obtain ⟨Ls, rfl, hlen, hok⟩ := fields_of_reloc fs (k + 1) ps h2
      refine ⟨L :: Ls, by simp, by simp [hlen], ?_⟩
      intro x hx
      simp only [List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hL
      · exact hok x hx

/-- **Inversion**: a module whose `Loc.dummy` relocation is `ktreesAst fs` is the located module,
with bodies relocating to the trees' expressions. -/
theorem ktreesAstAt_of_reloc (fs : List (String × KFn)) (p : Module Loc)
    (h : relocModule Loc.dummy p = ktreesAst fs) :
    ∃ T0 T1 Ls, p = ktreesAstAt fs T0 T1 Ls ∧ Ls.length = fs.length ∧ BodiesOk fs Ls := by
  rcases p with _ | ⟨p0, _ | ⟨p1, ps⟩⟩ <;>
    simp [relocModule, relocLocatedFields, ktreesAst] at h
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨T0, rfl⟩ := ktypeAt_of_reloc .i32 p0 h0
  obtain ⟨T1, rfl⟩ := ktypeAt_of_reloc .i64 p1 h1
  obtain ⟨Ls, rfl, hlen, hok⟩ := fields_of_reloc fs 0 ps (by simpa using h2)
  exact ⟨T0, T1, Ls, rfl, hlen, hok⟩

/-! ## Driver stages that do not read the bodies -/

theorem foldl_snd_append {α β γ : Type} (g : α → γ) :
    ∀ (L : List α) (b : β × List γ), L.foldl (fun b a => (b.1, b.2 ++ [g a])) b =
      (b.1, b.2 ++ L.map g)
  | [], b => by simp
  | a :: L, b => by simp [foldl_snd_append g L]

theorem ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) : (Except.ok x >>= f) = f x := rfl

theorem foldl_functions {α β : Type} (g : α → String × Elab.FuncSig) :
    ∀ (L : List α) (b : β × Elab.ModuleEnv),
      L.foldl (fun b a => (b.1, { b.2 with functions := b.2.functions ++ [g a] })) b =
        (b.1, { b.2 with functions := b.2.functions ++ L.map g })
  | [], b => by simp
  | a :: L, b => by simp [foldl_functions g L]

theorem filterMap_none {α β : Type} (l : List α) :
    l.filterMap (fun _ => (none : Option β)) = [] := by
  simp

theorem foldl_fst_append {α β γ : Type} (g : α → γ) :
    ∀ (L : List α) (b : List γ × β), L.foldl (fun b a => (b.1 ++ [g a], b.2)) b =
      (b.1 ++ L.map g, b.2)
  | [], b => by simp
  | a :: L, b => by simp [foldl_fst_append g L]

theorem foldl_keep {α β : Type} : ∀ (L : List α) (b : β), L.foldl (fun b _ => b) b = b
  | [], _ => rfl
  | _ :: L, b => foldl_keep L b

variable (fs : List (String × KFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs)

theorem fieldsAt_eq : ktreesAstAt fs T0 T1 Ls =
    [ktypeAt .i32 T0, ktypeAt .i64 T1] ++
      (fs.zipIdx.zip Ls).map fun y => kfnAt y.1.2 y.1.1.2 y.1.1.1 y.2 := rfl

theorem hasConditionalField_at : Lower.hasConditionalField (ktreesAstAt fs T0 T1 Ls) = false := by
  simp only [Lower.hasConditionalField, fieldsAt_eq, List.any_append, List.any_map]
  simp [ktypeAt, kfnAt]

theorem flattenConditionals_at :
    Lower.flattenConditionals (ktreesAstAt fs T0 T1 Ls) = ktreesAstAt fs T0 T1 Ls :=
  Lower.flattenConditionals_of_hasConditionalField (hasConditionalField_at fs T0 T1 Ls)

theorem flattenSelected_at (sel : Lower.Selection) :
    Lower.flattenSelected sel (ktreesAstAt fs T0 T1 Ls) = ktreesAstAt fs T0 T1 Ls :=
  Lower.flattenSelected_of_hasConditionalField sel (hasConditionalField_at fs T0 T1 Ls)

theorem expandSplices_at :
    Lower.expandSplices (ktreesAstAt fs T0 T1 Ls) = .ok (ktreesAstAt fs T0 T1 Ls) := by
  unfold Lower.expandSplices
  rw [fieldsAt_eq]
  simp only [List.cons_append, List.nil_append, List.forIn_cons, List.forIn_map]
  simp only [kfnAt, List.forIn_pure_yield_eq_foldl]
  simp only [foldl_snd_append]
  with_unfolding_all rfl

theorem collectEnv_at :
    Lower.collectEnv (ktreesAstAt fs T0 T1 Ls) = .ok (kTypesAt T0 T1, kEnvAt fs T0 T1 Ls) := by
  unfold Lower.collectEnv
  rw [fieldsAt_eq]
  simp only [List.cons_append, List.nil_append, List.forIn_cons, List.forIn_map]
  simp only [kfnAt, ktypeAt, List.forIn_pure_yield_eq_foldl, List.forIn_nil, Lower.funcSigOf,
    Prod.mk.eta, foldl_keep]
  simp only [pure_bind, ok_bind, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
    List.forIn_pure_yield_eq_foldl]
  simp only [foldl_functions, List.filterMap_cons, List.filterMap_map, Function.comp_def,
    filterMap_none, List.nil_append]
  simp only [Lower.sigOf, List.map_cons, List.map_nil, kTypesAt, kEnvAt, kSubAt, kSig, tyNum,
    KTreesLex.typeName_zero, KTreesLex.typeName_one]
  with_unfolding_all rfl

/-! ## The export name: bytes back to the `String` -/

theorem byteArray_toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r hlt ih =>
    have hi : i < b.data.toList.length := by simpa using hlt
    rw [ih, List.drop_eq_getElem_cons hi]
    simp [ByteArray.get!, getElem!_pos, hlt]
  | case2 i r hlt =>
    have hle : b.data.toList.length ≤ i := by simpa using Nat.le_of_not_lt hlt
    simp [List.drop_eq_nil_of_le hle]

/-- The UTF-8 bytes of any `String` decode back to it. -/
theorem fromUTF8?_toUTF8_toList (name : String) :
    String.fromUTF8? ⟨name.toUTF8.toList.toArray⟩ = some name := by
  have : (⟨name.toUTF8.toList.toArray⟩ : ByteArray) = name.toUTF8 := by
    simp [ByteArray.toList, byteArray_toList_loop]
  rw [this]; simp [String.fromUTF8?, name.isValidUTF8]

theorem fromUTF8?_toByteArray_toList (name : String) :
    String.fromUTF8? ⟨name.toByteArray.toList.toArray⟩ = some name := by
  simpa using fromUTF8?_toUTF8_toList name

/-- **The export attribute** of a function field, at any locations, names the function's export. -/
theorem exports_kfnAt (f name : String) (lv sp : Loc) :
    Lower.exports f
      [{ name := "export", value := some (.mk (.string none name.toUTF8.toList) lv {}),
         guard := none, span := sp }] = .ok [name] := by
  simp [Lower.exports, Lower.exportName, Lower.stringValue?, fromUTF8?_toByteArray_toList]

/-! ## The module checks -/

theorem checkTypeNames_at : Lower.Check.checkTypeNames (ktreesAstAt fs T0 T1 Ls) = .ok () := by
  unfold Lower.Check.checkTypeNames
  rw [fieldsAt_eq]
  simp only [List.cons_append, List.nil_append, List.forIn_cons, List.forIn_map,
    List.filterMap_cons, List.filterMap_map, Function.comp_def]
  simp only [kfnAt, ktypeAt, List.forIn_pure_yield_eq_foldl, foldl_keep]
  simp [tyNum, KTreesLex.typeName_zero, KTreesLex.typeName_one, Lower.Check.reservedTypeNames,
    Lower.Check.checkUniqueParams]
  rfl

/-- The export attribute of a function field, at any locations. -/
abbrev kattr (name : String) (lv sp : Loc) : Attribute :=
  { name := "export", value := some (.mk (.string none name.toUTF8.toList) lv {}), guard := none,
    span := sp }

theorem checkAttrs_kattr (x : Ident) (ty : Option Ident) (s : Option FuncType)
    (b : Option Ident × List (Instr Loc)) (as : List Attribute) (name : String) (lv sp : Loc) :
    Lower.Check.checkAttrs (Lower.Check.allowedAttrs (.func x ty s b as)) [kattr name lv sp] =
      .ok () := rfl

theorem checkPriority_kattr (name : String) (lv sp : Loc) :
    Lower.Check.checkPriority [kattr name lv sp] = .ok () := rfl

theorem any_start_kattr (name : String) (lv sp : Loc) :
    ([kattr name lv sp].any fun x => x.name == "start") = false := rfl

theorem lname0 : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem lname1 : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem checkUniqueParams_k (l0 l1 p0 p1 : Loc) (v0 v1 : ValType) (r : List ValType) :
    Lower.Check.checkUniqueParams ⟨[⟨(some ⟨Convert.localName 0, l0⟩, v0), p0⟩,
      ⟨(some ⟨Convert.localName 1, l1⟩, v1), p1⟩], r⟩ = .ok () := by
  simp [Lower.Check.checkUniqueParams, lname0, lname1]
  rfl

theorem flatMap_single {α β : Type} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l <;> simp_all

theorem names_zip (hlen : Ls.length = fs.length) :
    (fs.zipIdx.zip Ls).map (fun a => a.1.1.1) = fs.map Prod.fst := by
  rw [show (fun a : ((String × KFn) × Nat) × KFnLocs => a.1.1.1) =
    (fun p : (String × KFn) × Nat => p.1.1) ∘ Prod.fst from rfl, ← List.map_map,
    List.map_fst_zip (by simp [hlen]), show (fun p : (String × KFn) × Nat => p.1.1) =
    Prod.fst ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]

theorem dup_nodup : ∀ l : List String, l.Nodup → Lower.Check.checkModule.dup l = none
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    simp [Lower.Check.checkModule.dup, hx, dup_nodup xs hxs]

theorem checkModule_at (hlen : Ls.length = fs.length) (hnd : (fs.map Prod.fst).Nodup) :
    Lower.Check.checkModule (ktreesAstAt fs T0 T1 Ls) = .ok () := by
  unfold Lower.Check.checkModule
  rw [checkTypeNames_at]
  rw [fieldsAt_eq]
  simp only [List.cons_append, List.nil_append, List.forIn_cons, List.forIn_map,
    List.filterMap_cons, List.filterMap_map, Function.comp_def, ok_bind]
  simp only [kfnAt, ktypeAt]
  simp only [checkAttrs_kattr, checkPriority_kattr, any_start_kattr, ok_bind,
    Bool.false_eq_true, ↓reduceIte, exports_kfnAt]
  simp only [List.forIn_pure_yield_eq_foldl, foldl_fst_append, Prod.mk.eta]
  simp only [Lower.Check.declaredSigs, List.flatMap_cons, List.flatMap_map, List.nil_append]
  simp only [flatMap_single, List.forIn_map, checkUniqueParams_k, ok_bind,
    List.forIn_pure_yield_eq_foldl, foldl_keep]
  have hdup := dup_nodup _ ((names_zip fs Ls hlen).symm ▸ hnd)
  simp [tyNum, KTreesLex.typeName_zero, KTreesLex.typeName_one, Lower.Check.reservedTypeNames,
    hdup]
  with_unfolding_all rfl

/-! ## From `SameUpToLoc` -/

/-- `ktreesAst fs` is fixed by `Loc.dummy` relocation. It is the relocation of the parsed module
(`parseTokens_ktreesKinds`), and relocation is idempotent. -/
theorem reloc_ktreesAst (fs : List (String × KFn)) :
    relocModule Loc.dummy (ktreesAst fs) = ktreesAst fs := by
  obtain ⟨ts, -, hk⟩ := lex_ktreesText fs
  obtain ⟨p, -, hp⟩ := parseTokens_ktreesKinds hk
  rw [← hp, relocModule_relocModule]

theorem ktreesAstAt_of_sameUpToLoc (fs : List (String × KFn)) {p : Module Loc}
    (h : SameUpToLoc p (ktreesAst fs)) :
    ∃ T0 T1 Ls, p = ktreesAstAt fs T0 T1 Ls ∧ Ls.length = fs.length ∧ BodiesOk fs Ls :=
  ktreesAstAt_of_reloc fs p
    (((sameUpToLoc_iff Loc.dummy).mp h).trans (reloc_ktreesAst fs))

theorem kEnvAt_functions (hlen : Ls.length = fs.length) :
    (kEnvAt fs T0 T1 Ls).functions =
      fs.zipIdx.map fun x => (Convert.funcName x.2, kSig x.1.2.1) := by
  simp only [kEnvAt]
  rw [show (fun y : ((String × KFn) × Nat) × KFnLocs => (Convert.funcName y.1.2, kSig y.1.1.2.1)) =
    (fun x : (String × KFn) × Nat => (Convert.funcName x.2, kSig x.1.2.1)) ∘ Prod.fst from rfl,
    ← List.map_map, List.map_fst_zip (by simp [hlen])]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix
