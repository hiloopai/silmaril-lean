module

public import Silmaril.Wasm.Wax.Full.Fragment.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Fragment

public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Proofs

open Silmaril.Wasm

theorem isSome_mapM {α β : Type} {f : α → Option β} :
    ∀ xs : List α, (xs.mapM f).isSome = xs.all fun x => (f x).isSome
  | [] => rfl
  | x :: xs => by
    cases h : f x <;> simp [List.mapM_cons, h, ← isSome_mapM xs]; cases xs.mapM f <;> rfl

@[simp] theorem any_const {α : Type} (x : Option α) (c : Bool) :
    x.any (fun _ => c) = (x.isSome && c) := by
  cases x <;> simp

@[simp] theorem isSome_ite_none {α : Type} (c : Prop) [Decidable c] (x : Option α) :
    (if c then none else x).isSome = (!decide c && x.isSome) := by
  by_cases h : c <;> simp [h]

@[simp] theorem isSome_ite_none' {α : Type} (c : Prop) [Decidable c] (x : Option α) :
    (if c then x else none).isSome = (decide c && x.isSome) := by
  by_cases h : c <;> simp [h]

theorem isSome_splitDefault (ls : List Label) : (splitDefault ls).isSome = !ls.isEmpty := by
  cases ls <;> rfl

theorem isSome_heap (h : Full.HeapType) : (retractHeapType h).isSome = okHeapType h := by
  cases h <;> rfl

theorem isSome_ref (r : Full.RefType) : (retractRefType r).isSome = okRefType r := by
  simp [retractRefType, okRefType, isSome_heap]

theorem isSome_val (t : Full.ValType) : (retractValType t).isSome = okValType t := by
  cases t <;> simp [retractValType, okValType, isSome_ref]

theorem isSome_storage (t : Full.StorageType) :
    (retractStorageType t).isSome = okStorageType t := by
  rcases t with t | (_ | _) <;> simp [retractStorageType, okStorageType, isSome_val]

theorem isSome_field (f : Full.FieldType) : (retractFieldType f).isSome = okFieldType f := by
  simp [retractFieldType, okFieldType, isSome_storage]

theorem isSome_func (s : Full.FuncType) : (retractFuncType s).isSome = okFuncType s := by
  simp [retractFuncType, okFuncType, Option.isSome_bind, isSome_mapM, isSome_val]

theorem isSome_comp (c : Full.CompType) : (retractCompType c).isSome = okCompType c := by
  cases c <;> simp [retractCompType, okCompType, Option.isSome_bind, isSome_mapM, isSome_field,
    isSome_func]

theorem isSome_typeDef (d : Located (Ident × SubType)) :
    (retractTypeDef d).isSome = okTypeDef d := by
  rcases d with ⟨⟨x, ⟨c, sup, fin, de, ds⟩⟩, l⟩
  cases de <;> cases ds <;> simp [retractTypeDef, okTypeDef, Option.isSome_bind, isSome_comp]

theorem isSome_block (s : Full.FuncType) : (retractBlockType s).isSome = okBlockType s := by
  rcases s with ⟨_ | ⟨p, ps⟩, _ | ⟨r, rs⟩⟩ <;>
    simp [retractBlockType, okBlockType, Option.isSome_bind, isSome_mapM, isSome_val]

theorem isSome_cast (c : Full.CastType) : (retractCastType c).isSome = okCastType c := by
  cases c <;> simp [retractCastType, okCastType, isSome_val]

theorem isSome_pattern (p : Option Ident × Option Full.ValType) :
    (retractPattern p).isSome = okPattern p := by
  rcases p with ⟨x, _ | t⟩ <;> simp [retractPattern, okPattern, Option.isSome_bind, isSome_val]

/-- **The retraction succeeds exactly on the full-side image** (instructions). -/
theorem isSome_instr (y : Full.Instr Loc) : (retractInstr y).isSome = inImageInstr y := by
  apply Full.Instr.rec
    (motive_1 := fun d => (retractDesc d).isSome = inImageDesc d)
    (motive_2 := fun y => (retractInstr y).isSome = inImageInstr y)
    (motive_3 := fun _ => True)
    (motive_4 := fun b => (retractInstrs b.desc).isSome = inImageInstrs b.desc)
    (motive_5 := fun o => (retractOptInstr o).isSome = inImageOptInstr o)
    (motive_6 := fun o => (retractOptBlock o).isSome = inImageOptBlock o)
    (motive_7 := fun _ => True)
    (motive_8 := fun _ => True)
    (motive_9 := fun is => (retractInstrs is).isSome = inImageInstrs is)
    (motive_10 := fun fs => (retractInits fs).isSome = inImageInits fs)
    (motive_11 := fun _ => True)
    (motive_12 := fun _ => True)
    (motive_13 := fun p => (retractOptInstr p.2).isSome = inImageOptInstr p.2)
    (motive_14 := fun _ => True)
  all_goals
    intros
    simp_all [retractInstr, retractDesc, retractInstrs, retractOptInstr, retractOptBlock,
      retractInits, inImageInstr, inImageDesc, inImageInstrs, inImageOptInstr, inImageOptBlock,
      inImageInits, Option.isSome_bind, isSome_mapM, isSome_block, isSome_cast, isSome_ref,
      isSome_pattern, isSome_splitDefault, Bool.and_assoc]

theorem isSome_optInstr (o : Option (Full.Instr Loc)) :
    (retractOptInstr o).isSome = inImageOptInstr o := by
  cases o <;> simp [retractOptInstr, inImageOptInstr, isSome_instr]

theorem isSome_instrs : ∀ is : List (Full.Instr Loc),
    (retractInstrs is).isSome = inImageInstrs is
  | [] => rfl
  | i :: is => by
    simp [retractInstrs, inImageInstrs, Option.isSome_bind, isSome_instr, isSome_instrs is]

theorem isSome_attribute (a : Full.Attribute) : (retractAttribute a).isSome = okAttribute a := by
  rcases a with ⟨n, v, _ | g, sp⟩ <;>
    simp [retractAttribute, okAttribute, Option.isSome_bind, isSome_optInstr]

theorem isSome_importKind (k : Full.ImportKind) :
    (retractImportKind k).isSome = okImportKind k := by
  rcases k with ⟨t, _ | s, _ | _⟩ | ⟨m, t⟩ | _ | _ | _ <;>
    simp [retractImportKind, okImportKind, Option.isSome_bind, isSome_func, isSome_val]

theorem isSome_importDecl (d : Located Full.ImportDecl) :
    (retractImportDecl d).isSome = okImportDecl d := by
  simp [retractImportDecl, okImportDecl, Option.isSome_bind, isSome_importKind, isSome_mapM,
    isSome_attribute]

theorem isSome_moduleField (f : Full.ModuleField Loc) : (retractField f).isSome = inImageField f := by
  rcases f with g | ⟨x, t⟩ | ⟨x, t, _ | s, ⟨lb, body⟩, as⟩ | ⟨x, m, _ | t, init, as⟩ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ <;>
    simp [retractField, inImageField, Option.isSome_bind, isSome_mapM, isSome_typeDef, isSome_val,
      isSome_func, isSome_instrs, isSome_instr, isSome_attribute, isSome_importDecl,
      Bool.and_assoc]

/-- **The retraction succeeds exactly on the full-side image** (modules). -/
theorem isSome_module (m : Full.Module Loc) : (retractModule m).isSome = inImageModule m := by
  simp [retractModule, inImageModule, isSome_mapM, isSome_moduleField]

/-! ## Relocation after retraction is the inclusion -/

@[simp] theorem relocIdent_fun (l : Loc) : relocIdent l = fun x => ⟨x.desc, l⟩ := rfl

theorem mapM_some_map {α β γ : Type} {g : α → Option β} {r : α → γ} {e : β → γ}
    (h : ∀ x y, g x = some y → r x = e y) :
    ∀ (xs : List α) (ys : List β), xs.mapM g = some ys → xs.map r = ys.map e
  | [], ys, hm => by simp at hm; simp [← hm]
  | x :: xs, ys, hm => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨y, hy, ys', hys, rfl⟩ := hm
    simp only [List.map_cons, h x y hy, mapM_some_map h xs ys' hys]

theorem reloc_heap (l : Loc) (h : Full.HeapType) (u : Wax.HeapType)
    (hu : retractHeapType h = some u) : relocHeapType l h = embedHeapType l u := by
  cases h <;> simp [retractHeapType] at hu <;> subst hu <;> rfl

theorem reloc_ref (l : Loc) (r : Full.RefType) (u : Wax.RefType)
    (hu : retractRefType r = some u) : relocRefType l r = embedRefType l u := by
  simp only [retractRefType, Option.map_eq_some_iff] at hu
  obtain ⟨h, hh, rfl⟩ := hu
  simp [relocRefType, embedRefType, reloc_heap l _ _ hh]

theorem reloc_val (l : Loc) (t : Full.ValType) (u : Wax.ValType)
    (hu : retractValType t = some u) : relocValType l t = embedValType l u := by
  cases t <;> simp [retractValType] at hu
  all_goals first
    | (subst hu; rfl)
    | (obtain ⟨r, hr, rfl⟩ := hu; simp [relocValType, embedValType, reloc_ref l _ _ hr])

theorem reloc_storage (l : Loc) (t : Full.StorageType) (u : Wax.StorageType)
    (hu : retractStorageType t = some u) : relocStorageType l t = embedStorageType l u := by
  rcases t with t | (_ | _) <;> simp [retractStorageType] at hu
  · obtain ⟨v, hv, rfl⟩ := hu; simp [relocStorageType, embedStorageType, reloc_val l _ _ hv]
  all_goals (subst hu; rfl)

theorem reloc_field (l : Loc) (f : Full.FieldType) (u : Wax.FieldType)
    (hu : retractFieldType f = some u) : relocFieldType l f = embedFieldType l u := by
  simp only [retractFieldType, Option.map_eq_some_iff] at hu
  obtain ⟨s, hs, rfl⟩ := hu
  simp [relocFieldType, embedFieldType, reloc_storage l _ _ hs]

theorem reloc_func (l : Loc) (s : Full.FuncType) (u : Wax.FuncType)
    (hu : retractFuncType s = some u) : relocFuncType l s = embedFuncType l u := by
  simp only [retractFuncType, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hu
  obtain ⟨ps, hps, rs, hrs, rfl⟩ := hu
  simp only [relocFuncType, embedFuncType, FuncType.mk.injEq]
  constructor
  · refine mapM_some_map (fun p q hq => ?_) _ _ hps
    simp only [Option.map_eq_some_iff] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    simp [reloc_val l _ _ ht, ident, Function.comp_def]
  · exact mapM_some_map (reloc_val l) _ _ hrs

theorem reloc_comp (l : Loc) (c : Full.CompType) (u : Wax.CompType)
    (hu : retractCompType c = some u) : relocCompType l c = embedCompType l u := by
  cases c with
  | struct fs =>
    simp only [retractCompType, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hu
    obtain ⟨gs, hgs, rfl⟩ := hu
    simp only [relocCompType, embedCompType, CompType.struct.injEq]
    refine mapM_some_map (fun f q hq => ?_) _ _ hgs
    by_cases hf : isSpliceField f
    · simp [hf] at hq
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hq
      obtain ⟨t, ht, rfl⟩ := hq
      simp [reloc_field l _ _ ht, relocIdent, ident]
  | array f =>
    simp only [retractCompType, Option.map_eq_some_iff] at hu
    obtain ⟨g, hg, rfl⟩ := hu
    simp [relocCompType, embedCompType, reloc_field l _ _ hg]
  | func s =>
    simp only [retractCompType, Option.map_eq_some_iff] at hu
    obtain ⟨g, hg, rfl⟩ := hu
    simp [relocCompType, embedCompType, reloc_func l _ _ hg]
  | cont x => simp [retractCompType] at hu

theorem reloc_typeDef (l : Loc) (d : Located (Ident × SubType)) (u : Wax.TypeDef)
    (hu : retractTypeDef d = some u) :
    (⟨(relocIdent l d.desc.1, relocSubType l d.desc.2), l⟩ : Located (Ident × SubType)) =
      embedTypeDef l u := by
  rcases d with ⟨⟨x, ⟨c, sup, fin, de, ds⟩⟩, ld⟩
  cases de <;> cases ds
  rotate_left
  all_goals try (simp [retractTypeDef] at hu; done)
  simp only [retractTypeDef, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hu
  obtain ⟨c', hc, rfl⟩ := hu
  simp [relocSubType, embedTypeDef, reloc_comp l _ _ hc, relocIdent, ident, Function.comp_def]

theorem reloc_block (l : Loc) (s : Full.FuncType) (u : Option Wax.BlockType)
    (hu : retractBlockType s = some u) : relocFuncType l s = embedBlockType l u := by
  rcases s with ⟨ps, rs⟩
  by_cases he : ps = [] ∧ rs = []
  · obtain ⟨rfl, rfl⟩ := he
    simp [retractBlockType] at hu
    subst hu; rfl
  · simp only [retractBlockType, List.isEmpty_iff, Bool.and_eq_true, he,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hu
    obtain ⟨ps', hps, rs', hrs, rfl⟩ := hu
    simp only [relocFuncType, embedBlockType, FuncType.mk.injEq]
    constructor
    · refine mapM_some_map (fun p q hq => ?_) _ _ hps
      rcases p with ⟨⟨_ | x, t⟩, lp⟩ <;> simp at hq
      simp [reloc_val l _ _ hq]
    · exact mapM_some_map (reloc_val l) _ _ hrs

theorem reloc_cast (l : Loc) (c : Full.CastType) (u : Wax.CastType)
    (hu : retractCastType c = some u) : relocCastType l c = embedCastType l u := by
  rcases c with t | _ | ⟨k, sg, st⟩ | t <;> simp [retractCastType] at hu
  · obtain ⟨v, hv, rfl⟩ := hu; simp [relocCastType, embedCastType, reloc_val l _ _ hv]
  · subst hu; cases k <;> cases sg <;> rfl
  · obtain ⟨v, hv, rfl⟩ := hu; simp [relocCastType, embedCastType, reloc_val l _ _ hv]

theorem reloc_pattern (l : Loc) (p : Option Ident × Option Full.ValType)
    (u : Option String × Option Wax.ValType) (hu : retractPattern p = some u) :
    (p.1.map (relocIdent l), p.2.map (relocValType l)) = embedPattern l u := by
  rcases p with ⟨x, _ | t⟩
  · simp [retractPattern] at hu; subst hu; simp [embedPattern, ident, Function.comp_def]
  · cases hv : retractValType t <;> simp [retractPattern, hv] at hu
    subst hu
    simp [embedPattern, ident, Function.comp_def, reloc_val l _ _ hv]

theorem reloc_splitDefault (l : Loc) (ls : List Label) (xs : List String) (d : String)
    (h : splitDefault ls = some (xs, d)) : ls.map (relocIdent l) = (xs ++ [d]).map (ident l) := by
  cases ls with
  | nil => simp [splitDefault] at h
  | cons a as =>
    simp only [splitDefault, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hne : (a :: as) ≠ [] := List.cons_ne_nil a as
    conv_lhs => rw [← List.dropLast_concat_getLast hne]
    simp [ident, Function.comp_def, List.getLast?_eq_some_getLast hne]

@[simp] theorem relocLocated_fun {α : Type} (l : Loc) :
    relocLocated (α := α) l = fun x => ⟨x.desc, l⟩ := rfl

@[simp] theorem relocBlock_eq (l : Loc) (b : Located (List (Full.Instr Loc))) :
    relocBlock l b = ⟨relocInstrs l b.desc, l⟩ := by
  cases b; rfl

@[simp] theorem embedSignage_retract (s : Full.Signage) : embedSignage (retractSignage s) = s := by
  cases s <;> rfl

@[simp] theorem embedBinop_retract (o : Full.BinOp) : embedBinop (retractBinop o) = o := by
  cases o <;> simp [retractBinop, embedBinop, Option.map_map, Function.comp_def]

@[simp] theorem embedUnop_retract (o : Full.UnOp) : embedUnop (retractUnop o) = o := by
  cases o <;> rfl

/-- Relocation agrees with the inclusion wherever `r` retracts (`True` where it does not). -/
abbrev Agrees {α β : Type} (r : Option β) (reloc : α) (embed : β → α) : Prop :=
  match r with
  | some m => reloc = embed m
  | none => True

/-- **Relocation after retraction is the inclusion** (instructions), in `Agrees` form. -/
theorem reloc_instr_agrees (l : Loc) (y : Full.Instr Loc) :
    Agrees (retractInstr y) (relocInstr l y) (embedInstr l) := by
  apply Full.Instr.rec
    (motive_1 := fun d => ∀ i,
      Agrees (retractDesc d) (relocInstr l (.mk d i {})) (embedInstr l))
    (motive_2 := fun y => Agrees (retractInstr y) (relocInstr l y) (embedInstr l))
    (motive_3 := fun _ => True)
    (motive_4 := fun b => Agrees (retractInstrs b.desc) (relocInstrs l b.desc) (embedInstrs l))
    (motive_5 := fun o => Agrees (retractOptInstr o) (relocOptInstr l o) (embedOptInstr l))
    (motive_6 := fun o => Agrees (retractOptBlock o) (relocOptBlock l o) (embedOptBlock l))
    (motive_7 := fun _ => True)
    (motive_8 := fun _ => True)
    (motive_9 := fun is => Agrees (retractInstrs is) (relocInstrs l is) (embedInstrs l))
    (motive_10 := fun fs => Agrees (retractInits fs) (relocInits l fs) (embedInits l))
    (motive_11 := fun _ => True)
    (motive_12 := fun _ => True)
    (motive_13 := fun p => Agrees (retractOptInstr p.2) (relocOptInstr l p.2) (embedOptInstr l))
    (motive_14 := fun _ => True)
  all_goals
    intros
    try trivial
  all_goals
    simp only [Agrees]
    split
    · rename_i hm
      simp only [retractInstr, retractDesc, retractInstrs, retractOptInstr, retractOptBlock,
        retractInits, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Option.map_eq_some_iff] at hm
      try casesm* _ ∧ _, ∃ _, _
      subst_vars
      try have := reloc_block l _ _ (by assumption)
      try have := reloc_cast l _ _ (by assumption)
      try have := reloc_ref l _ _ (by assumption)
      try have := reloc_splitDefault l _ _ _ (by assumption)
      try have := mapM_some_map (reloc_pattern l) _ _ (by assumption)
      simp_all [Agrees, relocInstr, relocDesc, relocInstrs, relocOptInstr, relocOptBlock,
        relocInits, relocHints, relocLocated, embedInstr, embedInstrs, embedOptInstr,
        embedOptBlock, embedInits, node, ident, relocLocated, Function.comp_def]
    · trivial

theorem reloc_instr (l : Loc) (y : Full.Instr Loc) (m : Wax.Instr)
    (h : retractInstr y = some m) : relocInstr l y = embedInstr l m := by
  have := reloc_instr_agrees l y
  simp only [Agrees, h] at this
  exact this

theorem reloc_instrs (l : Loc) : ∀ (is : List (Full.Instr Loc)) (m : List Wax.Instr),
    retractInstrs is = some m → relocInstrs l is = embedInstrs l m
  | [], m, h => by simp [retractInstrs] at h; subst h; rfl
  | i :: is, m, h => by
    simp only [retractInstrs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, as, has, rfl⟩ := h
    simp [relocInstrs, embedInstrs, reloc_instr l _ _ ha, reloc_instrs l is as has]

theorem reloc_optInstr (l : Loc) (o : Option (Full.Instr Loc)) (m : Option Wax.Instr)
    (h : retractOptInstr o = some m) : relocOptInstr l o = embedOptInstr l m := by
  cases o <;> simp [retractOptInstr] at h
  · subst h; rfl
  · obtain ⟨a, ha, rfl⟩ := h; simp [relocOptInstr, embedOptInstr, reloc_instr l _ _ ha]

/-! ## The image predicate does not see locations -/

@[simp] theorem ok_heap (l : Loc) (h : Full.HeapType) : okHeapType (relocHeapType l h) = okHeapType h := by
  cases h <;> rfl

@[simp] theorem ok_ref (l : Loc) (r : Full.RefType) : okRefType (relocRefType l r) = okRefType r := by
  simp [okRefType, relocRefType]

@[simp] theorem ok_val (l : Loc) (t : Full.ValType) : okValType (relocValType l t) = okValType t := by
  cases t <;> simp [okValType, relocValType]

@[simp] theorem ok_storage (l : Loc) (t : Full.StorageType) :
    okStorageType (relocStorageType l t) = okStorageType t := by
  cases t <;> simp [okStorageType, relocStorageType]

@[simp] theorem ok_field (l : Loc) (f : Full.FieldType) :
    okFieldType (relocFieldType l f) = okFieldType f := by
  simp [okFieldType, relocFieldType]

@[simp] theorem ok_func (l : Loc) (s : Full.FuncType) : okFuncType (relocFuncType l s) = okFuncType s := by
  simp [okFuncType, relocFuncType, Function.comp_def]

@[simp] theorem ok_block (l : Loc) (s : Full.FuncType) :
    okBlockType (relocFuncType l s) = okBlockType s := by
  simp [okBlockType, relocFuncType, Function.comp_def]

@[simp] theorem ok_comp (l : Loc) (c : Full.CompType) : okCompType (relocCompType l c) = okCompType c := by
  cases c <;> simp [okCompType, relocCompType, isSpliceField, Function.comp_def]

@[simp] theorem ok_cast (l : Loc) (c : Full.CastType) : okCastType (relocCastType l c) = okCastType c := by
  cases c <;> simp [okCastType, relocCastType]

@[simp] theorem ok_optVal (l : Loc) (o : Option Full.ValType) :
    (o.map (relocValType l)).all okValType = o.all okValType := by
  cases o <;> simp

theorem okPattern_def : okPattern = fun p => p.2.all okValType := rfl

@[simp] theorem ok_optFunc (l : Loc) (o : Option Full.FuncType) :
    (o.map (relocFuncType l)).all okFuncType = o.all okFuncType := by
  cases o <;> simp

@[simp] theorem relocHints_eq_empty (l : Loc) (h : Hints) : relocHints l h = {} ↔ h = {} := by
  rcases h with ⟨_ | _, _ | _, _ | _⟩ <;> simp [relocHints]

/-- **The image predicate does not see locations** (instructions). -/
theorem inImage_reloc (l : Loc) (y : Full.Instr Loc) :
    inImageInstr (relocInstr l y) = inImageInstr y := by
  apply Full.Instr.rec
    (motive_1 := fun d => inImageDesc (relocDesc l d) = inImageDesc d)
    (motive_2 := fun y => inImageInstr (relocInstr l y) = inImageInstr y)
    (motive_3 := fun _ => True)
    (motive_4 := fun b => inImageInstrs (relocInstrs l b.desc) = inImageInstrs b.desc)
    (motive_5 := fun o => inImageOptInstr (relocOptInstr l o) = inImageOptInstr o)
    (motive_6 := fun o => inImageOptBlock (relocOptBlock l o) = inImageOptBlock o)
    (motive_7 := fun _ => True)
    (motive_8 := fun _ => True)
    (motive_9 := fun is => inImageInstrs (relocInstrs l is) = inImageInstrs is)
    (motive_10 := fun fs => inImageInits (relocInits l fs) = inImageInits fs)
    (motive_11 := fun _ => True)
    (motive_12 := fun _ => True)
    (motive_13 := fun p => inImageOptInstr (relocOptInstr l p.2) = inImageOptInstr p.2)
    (motive_14 := fun _ => True)
  all_goals
    intros
    try trivial
  all_goals
    simp_all [inImageInstr, inImageDesc, inImageInstrs, inImageOptBlock, inImageInits, relocInstr,
      relocDesc, relocInstrs, relocOptBlock, relocInits, okPattern_def, Function.comp_def]

/-! ## Module level -/

theorem inImage_relocs (l : Loc) : ∀ is : List (Full.Instr Loc),
    inImageInstrs (relocInstrs l is) = inImageInstrs is
  | [] => rfl
  | i :: is => by simp [relocInstrs, inImageInstrs, inImage_reloc, inImage_relocs l is]

theorem inImage_relocOpt (l : Loc) (o : Option (Full.Instr Loc)) :
    inImageOptInstr (relocOptInstr l o) = inImageOptInstr o := by
  cases o <;> simp [relocOptInstr, inImageOptInstr, inImage_reloc]

@[simp] theorem ok_attribute (l : Loc) (a : Full.Attribute) :
    okAttribute (relocAttribute l a) = okAttribute a := by
  simp [okAttribute, relocAttribute, inImage_relocOpt]

@[simp] theorem ok_importDecl (l : Loc) (d : Located Full.ImportDecl) :
    okImportDecl (relocImportDecl l d) = okImportDecl d := by
  rcases d with ⟨⟨x, k, as⟩, ld⟩
  cases k <;> simp [okImportDecl, relocImportDecl, okImportKind, relocImportKind,
    Function.comp_def]

@[simp] theorem ok_typeDef (l : Loc) (d : Located (Ident × SubType)) :
    okTypeDef ⟨(⟨d.desc.1.desc, l⟩, relocSubType l d.desc.2), l⟩ = okTypeDef d := by
  simp [okTypeDef, relocSubType]

theorem inImage_relocField (l : Loc) (f : Full.ModuleField Loc) :
    inImageField (relocField l f) = inImageField f := by
  cases f <;> simp [relocField, inImageField, relocRecType, Function.comp_def, inImage_relocs,
    inImage_reloc]

theorem inImage_relocModule (l : Loc) : ∀ m : Full.Module Loc,
    inImageModule (relocModule l m) = inImageModule m
  | [] => rfl
  | ⟨f, lf⟩ :: m => by
    have := inImage_relocModule l m
    simp only [relocModule] at this
    simp [relocModule, relocLocatedFields, relocLocatedField, inImageModule,
      inImage_relocField] at this ⊢
    rw [this]

theorem reloc_attribute (l : Loc) (a : Full.Attribute) (b : Wax.Attribute)
    (h : retractAttribute a = some b) : relocAttribute l a = embedAttribute l b := by
  rcases a with ⟨n, v, _ | g, sp⟩
  · cases hv : retractOptInstr v <;> simp [retractAttribute, hv] at h
    subst h
    simp [relocAttribute, embedAttribute, reloc_optInstr l _ _ hv]
  · simp [retractAttribute] at h

theorem reloc_attributes (l : Loc) (as : List Full.Attribute) (bs : List Wax.Attribute)
    (h : as.mapM retractAttribute = some bs) :
    as.map (relocAttribute l) = bs.map (embedAttribute l) :=
  mapM_some_map (reloc_attribute l) as bs h

theorem reloc_optFunc (l : Loc) (s : Option Full.FuncType) (u : Option Wax.FuncType)
    (h : s.mapM retractFuncType = some u) : s.map (relocFuncType l) = u.map (embedFuncType l) := by
  cases s <;> simp at h
  · subst h; rfl
  · obtain ⟨v, hv, rfl⟩ := h; simp [reloc_func l _ _ hv]

theorem reloc_optVal (l : Loc) (s : Option Full.ValType) (u : Option Wax.ValType)
    (h : s.mapM retractValType = some u) : s.map (relocValType l) = u.map (embedValType l) := by
  cases s <;> simp at h
  · subst h; rfl
  · obtain ⟨v, hv, rfl⟩ := h; simp [reloc_val l _ _ hv]

theorem reloc_importDecl (l : Loc) (d : Located Full.ImportDecl) (u : Wax.ImportDecl)
    (h : retractImportDecl d = some u) : relocImportDecl l d = embedImportDecl l u := by
  rcases d with ⟨⟨x, k, as⟩, ld⟩
  simp only [retractImportDecl, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨k', hk, as', has, rfl⟩ := h
  have hk' : relocImportKind l k = embedImportKind l k' := by
    rcases k with ⟨t, s, _ | _⟩ | ⟨m, t⟩ | _ | _ | _
    · cases hs : s.mapM retractFuncType <;> simp [retractImportKind, hs] at hk
      subst hk
      simp [relocImportKind, embedImportKind, reloc_optFunc l _ _ hs, ident, Function.comp_def]
    all_goals simp [retractImportKind] at hk
    · obtain ⟨t', ht, rfl⟩ := hk
      simp [relocImportKind, embedImportKind, reloc_val l _ _ ht]
  simp [relocImportDecl, embedImportDecl, hk', reloc_attributes l _ _ has, ident]

theorem reloc_moduleField (l : Loc) (f : Full.ModuleField Loc) (u : Wax.Field)
    (h : retractField f = some u) : relocField l f = embedField l u := by
  cases f <;> simp only [retractField, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at h
  all_goals casesm* _ ∧ _, ∃ _, _
  all_goals subst_vars
  case type_ g h =>
    simp only [relocField, embedField, relocRecType, ModuleField.type_.injEq]
    exact mapM_some_map (reloc_typeDef l) _ _ h
  case typeAlias x t a h => simp [relocField, embedField, reloc_val l _ _ h, ident]
  case func x t s body as a h1 b h2 c h3 =>
    obtain ⟨lb, body⟩ := body
    simp [relocField, embedField, reloc_optFunc l _ _ h1, reloc_instrs l _ _ h2,
      reloc_attributes l _ _ h3, ident, Function.comp_def]
  case global x m t init as a h1 b h2 c h3 =>
    simp [relocField, embedField, reloc_optVal l _ _ h1, reloc_instr l _ _ h2,
      reloc_attributes l _ _ h3, ident]
  case import_ mod m hm a h =>
    simp [relocField, embedField, reloc_importDecl l _ _ h, moduleBytes_of_moduleText hm]
  case importGroup mod m hm a h =>
    simp [relocField, embedField, mapM_some_map (reloc_importDecl l) _ _ h,
      moduleBytes_of_moduleText hm]


/-- **Relocation after retraction is the inclusion** (modules). -/
theorem reloc_module (l : Loc) : ∀ (y : Full.Module Loc) (m : Wax.Module),
    retractModule y = some m → relocModule l y = embedModule l m
  | [], m, h => by simp [retractModule] at h; subst h; rfl
  | ⟨f, lf⟩ :: y, m, h => by
    simp only [retractModule, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨g, hg, gs, hgs, rfl⟩ := h
    have := reloc_module l y gs hgs
    simp only [relocModule] at this
    simp [relocModule, relocLocatedFields, relocLocatedField, embedModule,
      reloc_moduleField l _ _ hg, this]

theorem mapM_some_forall {α β : Type} {g : α → Option β} {P : β → Prop}
    (hg : ∀ x y, g x = some y → P y) :
    ∀ (xs : List α) (ys : List β), xs.mapM g = some ys → ∀ y ∈ ys, P y
  | [], ys, h => by simp at h; subst h; simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys, rfl⟩ := h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hg x z hy
    · exact mapM_some_forall hg xs ys' hys z hz

theorem compSpliceFree_of_retract (c : Full.CompType) (u : Wax.CompType)
    (h : retractCompType c = some u) : compSpliceFree u = true := by
  cases c with
  | struct fs =>
    simp only [retractCompType, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨gs, hgs, rfl⟩ := h
    simp only [compSpliceFree, List.all_eq_true, bne_iff_ne, ne_eq]
    refine mapM_some_forall (fun f q hq => ?_) _ _ hgs
    by_cases hf : isSpliceField f
    · simp [hf] at hq
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hq
      obtain ⟨_, _, rfl⟩ := hq
      simp only [isSpliceField, beq_iff_eq] at hf
      exact hf
  | array f => simp only [retractCompType, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
  | func s => simp only [retractCompType, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
  | cont x => simp [retractCompType] at h

/-- The retraction lands in the domain of the inclusion. -/
theorem spliceFree_of_retract (y : Full.Module Loc) (m : Wax.Module)
    (h : retractModule y = some m) : spliceFree m = true := by
  simp only [spliceFree, List.all_eq_true]
  refine mapM_some_forall ?_ _ _ h
  intro f u hu
  cases u with
  | types g' => ?_
  | _ => rfl
  rcases f with ⟨f, lf⟩
  cases f <;> simp [retractField, Option.bind_eq_some_iff] at hu
  rename_i gs
  simp only [fieldSpliceFree, List.all_eq_true]
  refine mapM_some_forall ?_ _ _ hu
  intro d e he
  obtain ⟨⟨x, ⟨c, sup, fin, de, ds⟩⟩, ld⟩ := d
  cases de <;> cases ds
  rotate_left
  all_goals try (simp [retractTypeDef] at he; done)
  simp only [retractTypeDef, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
  obtain ⟨c', hc, rfl⟩ := he
  exact compSpliceFree_of_retract c c' hc

end Silmaril.Wasm.Wax.Full.Fragment.Proofs
