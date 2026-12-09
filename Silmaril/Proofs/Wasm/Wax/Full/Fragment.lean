module

public import Silmaril.Wasm.Wax.Full.Fragment.Defs

/-! # Proofs: the fragment-to-full inclusion

See `Silmaril.Wasm.Wax.Full.Fragment.Thms` for the statements.

The retraction undoes the inclusion up to `normBlockType`, and the inclusion does not see
`normBlockType`. Both are proved by one induction over the nested fragment AST
(`Wax.Instr.rec`, whose six motives cover instructions, instruction lists and options, and
struct-literal fields).
-/

public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Proofs

open Silmaril.Wasm

/-- `mapM` of a pointwise retraction over a mapped list. -/
theorem mapM_map_of {α β γ : Type} {f : α → β} {g : β → Option γ} {n : α → γ} :
    ∀ xs : List α, (∀ a ∈ xs, g (f a) = some (n a)) → (xs.map f).mapM g = some (xs.map n)
  | [], _ => rfl
  | a :: xs, h => by
    simp [List.mapM_cons, h a (by simp), mapM_map_of xs (fun b hb => h b (by simp [hb]))]

theorem mapM_map_id {α β : Type} {f : α → β} {g : β → Option α} (xs : List α)
    (h : ∀ a ∈ xs, g (f a) = some a) : (xs.map f).mapM g = some xs := by
  simpa using mapM_map_of (n := id) xs h

theorem retractSignage_embed (s : Wax.Signage) : retractSignage (embedSignage s) = s := by
  cases s <;> rfl

theorem retractHeapType_embed (l : Loc) (h : Wax.HeapType) :
    retractHeapType (embedHeapType l h) = some h := by
  rcases h with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl

theorem retractRefType_embed (l : Loc) (r : Wax.RefType) :
    retractRefType (embedRefType l r) = some r := by
  simp [retractRefType, embedRefType, retractHeapType_embed]

theorem retractValType_embed (l : Loc) (t : Wax.ValType) :
    retractValType (embedValType l t) = some t := by
  cases t <;> simp [retractValType, embedValType, retractRefType_embed, ident]

theorem retractFieldType_embed (l : Loc) (f : Wax.FieldType) :
    retractFieldType (embedFieldType l f) = some f := by
  rcases f with ⟨m, (t | _ | _)⟩ <;>
    simp [retractFieldType, embedFieldType, retractStorageType, embedStorageType,
      retractValType_embed]

theorem retractFuncType_embed (l : Loc) (s : Wax.FuncType) :
    retractFuncType (embedFuncType l s) = some s := by
  rcases s with ⟨ps, rs⟩
  simp only [retractFuncType, embedFuncType]
  rw [mapM_map_id ps (by
      rintro ⟨x, t⟩ -; cases x <;> simp [retractValType_embed, ident]),
    mapM_map_id rs (fun t _ => retractValType_embed l t)]
  rfl

theorem retractCompType_embed (l : Loc) (c : Wax.CompType) (h : compSpliceFree c = true) :
    retractCompType (embedCompType l c) = some c := by
  cases c with
  | struct fs =>
    simp only [compSpliceFree, List.all_eq_true, bne_iff_ne, ne_eq] at h
    simp only [retractCompType, embedCompType]
    rw [mapM_map_id fs (by
      rintro ⟨x, f⟩ hx
      simp [isSpliceField, ident, h _ hx, retractFieldType_embed])]
    rfl
  | array f => simp [retractCompType, embedCompType, retractFieldType_embed]
  | func s => simp [retractCompType, embedCompType, retractFuncType_embed]

theorem retractTypeDef_embed (l : Loc) (d : Wax.TypeDef) (h : compSpliceFree d.comp = true) :
    retractTypeDef (embedTypeDef l d) = some d := by
  rcases d with ⟨x, s, f, c⟩
  cases s <;> simp_all [retractTypeDef, embedTypeDef, retractCompType_embed, ident]

theorem retractBlockType_embed (l : Loc) (bt : Option Wax.BlockType) :
    retractBlockType (embedBlockType l bt) = some (normBlockType bt) := by
  rcases bt with _ | ⟨ps, rs⟩
  · rfl
  · have hp : (ps.map fun t => (⟨(none, embedValType l t), l⟩ : Located _)).mapM
        (fun p : Located (Option Ident × Wax.Full.ValType) =>
          if p.desc.1.isSome then none else retractValType p.desc.2) = some ps :=
      mapM_map_id ps (fun t _ => by simp [retractValType_embed])
    have hr := mapM_map_id rs (fun t _ => retractValType_embed l t)
    rcases ps with _ | ⟨p, ps⟩ <;> rcases rs with _ | ⟨r, rs⟩ <;>
      simp_all [retractBlockType, embedBlockType, normBlockType]

theorem retractCastType_embed (l : Loc) (c : Wax.CastType) :
    retractCastType (embedCastType l c) = some c := by
  rcases c with _ | ⟨k, s, _⟩ | _
  · simp [retractCastType, embedCastType, retractValType_embed]
  · cases k <;> cases s <;> rfl
  · simp [retractCastType, embedCastType, retractValType_embed]

theorem retractBinop_embed (o : Wax.Binop) : retractBinop (embedBinop o) = o := by
  cases o <;> simp [retractBinop, embedBinop, retractSignage_embed, Option.map_map,
    Function.comp_def]

theorem retractUnop_embed (o : Wax.Unop) : retractUnop (embedUnop o) = o := by
  cases o <;> rfl

theorem splitDefault_embed (l : Loc) (ls : List String) (d : String) :
    splitDefault ((ls ++ [d]).map (ident l)) = some (ls, d) := by
  cases h : (ls ++ [d]).map (ident l) with
  | nil => simp at h
  | cons a as =>
    rw [← h]
    simp [splitDefault, ident, Function.comp_def]

theorem retractPattern_embed (l : Loc) (p : Option String × Option Wax.ValType) :
    retractPattern (embedPattern l p) = some p := by
  rcases p with ⟨x, _ | t⟩ <;> cases x <;>
    simp [retractPattern, embedPattern, retractValType_embed, ident]

theorem mapM_some {α : Type} : ∀ xs : List α, xs.mapM (fun x => some x) = some xs
  | [] => rfl
  | a :: xs => by simp [List.mapM_cons, mapM_some xs]

theorem splitDefault_embed' (l : Loc) (ls : List String) (d : String) :
    splitDefault (ls.map (ident l) ++ [⟨d, l⟩]) = some (ls, d) := by
  simpa [ident] using splitDefault_embed l ls d

/-- **Retraction after inclusion**, at every node of the nested instruction syntax. -/
theorem retractInstr_embed (l : Loc) (i : Wax.Instr) :
    retractInstr (embedInstr l i) = some (normInstr i) := by
  induction i using Wax.Instr.rec
    (motive_2 := fun is => retractInstrs (embedInstrs l is) = some (normInstrs is))
    (motive_3 := fun o => retractOptInstr (embedOptInstr l o) = some (normOptInstr o))
    (motive_4 := fun o => retractOptBlock (embedOptBlock l o) = some (normOptBlock o))
    (motive_5 := fun fs => retractInits (embedInits l fs) = some (normInits fs))
    (motive_6 := fun p => retractOptInstr (embedOptInstr l p.2) = some (normOptInstr p.2))
  all_goals
    simp_all [embedInstr, embedInstrs, embedOptInstr, embedOptBlock, embedInits, node,
      retractInstr, retractDesc, retractInstrs, retractOptInstr, retractOptBlock, retractInits,
      normInstr, normInstrs, normOptInstr, normOptBlock, normInits, ident,
      retractBlockType_embed, retractCastType_embed, retractRefType_embed, retractBinop_embed,
      retractUnop_embed, splitDefault_embed', retractPattern_embed, mapM_some,
      Function.comp_def]


theorem embedBlockType_norm (l : Loc) (bt : Option Wax.BlockType) :
    embedBlockType l (normBlockType bt) = embedBlockType l bt := by
  rcases bt with _ | ⟨_ | _, _ | _⟩ <;> rfl

/-- **The inclusion does not see `normBlockType`.** -/
theorem embedInstr_norm (l : Loc) (i : Wax.Instr) :
    embedInstr l (normInstr i) = embedInstr l i := by
  induction i using Wax.Instr.rec
    (motive_2 := fun is => embedInstrs l (normInstrs is) = embedInstrs l is)
    (motive_3 := fun o => embedOptInstr l (normOptInstr o) = embedOptInstr l o)
    (motive_4 := fun o => embedOptBlock l (normOptBlock o) = embedOptBlock l o)
    (motive_5 := fun fs => embedInits l (normInits fs) = embedInits l fs)
    (motive_6 := fun p => embedOptInstr l (normOptInstr p.2) = embedOptInstr l p.2)
  all_goals
    simp_all [embedInstr, embedInstrs, embedOptInstr, embedOptBlock, embedInits,
      normInstr, normInstrs, normOptInstr, normOptBlock, normInits, embedBlockType_norm]

theorem retractInstrs_embed (l : Loc) (is : List Wax.Instr) :
    retractInstrs (embedInstrs l is) = some (normInstrs is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp [embedInstrs, retractInstrs, normInstrs, retractInstr_embed, ih]

theorem embedInstrs_norm (l : Loc) (is : List Wax.Instr) :
    embedInstrs l (normInstrs is) = embedInstrs l is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [embedInstrs, normInstrs, embedInstr_norm, ih]

theorem retractOptInstr_embed (l : Loc) (o : Option Wax.Instr) :
    retractOptInstr (embedOptInstr l o) = some (normOptInstr o) := by
  cases o <;> simp [embedOptInstr, retractOptInstr, normOptInstr, retractInstr_embed]

theorem embedOptInstr_norm (l : Loc) (o : Option Wax.Instr) :
    embedOptInstr l (normOptInstr o) = embedOptInstr l o := by
  cases o <;> simp [embedOptInstr, normOptInstr, embedInstr_norm]

theorem retractAttribute_embed (l : Loc) (a : Wax.Attribute) :
    retractAttribute (embedAttribute l a) = some (normAttribute a) := by
  simp [retractAttribute, embedAttribute, normAttribute, retractOptInstr_embed]

theorem retractAttributes_embed (l : Loc) (as : List Wax.Attribute) :
    (as.map (embedAttribute l)).mapM retractAttribute = some (as.map normAttribute) :=
  mapM_map_of as fun a _ => retractAttribute_embed l a

theorem retractAttributes_embed' (l : Loc) (as : List Wax.Attribute) :
    as.mapM (retractAttribute ∘ embedAttribute l) = some (as.map normAttribute) := by
  rw [← retractAttributes_embed l as, List.mapM_map]

theorem retractOptFuncType_embed (l : Loc) (s : Option Wax.FuncType) :
    Option.mapM retractFuncType (s.map (embedFuncType l)) = some s := by
  cases s <;> simp [retractFuncType_embed]

theorem retractOptValType_embed (l : Loc) (t : Option Wax.ValType) :
    Option.mapM retractValType (t.map (embedValType l)) = some t := by
  cases t <;> simp [retractValType_embed]

theorem embedAttribute_norm (l : Loc) (a : Wax.Attribute) :
    embedAttribute l (normAttribute a) = embedAttribute l a := by
  simp [embedAttribute, normAttribute, embedOptInstr_norm]

theorem retractImportDecl_embed (l : Loc) (d : Wax.ImportDecl) :
    retractImportDecl (embedImportDecl l d) = some (normImportDecl d) := by
  rcases d with ⟨x, k, as⟩
  have hk : retractImportKind (embedImportKind l k) = some k := by
    rcases k with ⟨t, s⟩ | ⟨m, t⟩
    · cases t <;> simp [retractImportKind, embedImportKind, ident, retractOptFuncType_embed]
    · simp [retractImportKind, embedImportKind, retractValType_embed]
  simp [retractImportDecl, embedImportDecl, normImportDecl, hk, retractAttributes_embed', ident]

theorem embedImportDecl_norm (l : Loc) (d : Wax.ImportDecl) :
    embedImportDecl l (normImportDecl d) = embedImportDecl l d := by
  simp [embedImportDecl, normImportDecl, Function.comp_def, embedAttribute_norm]

theorem moduleText_moduleBytes (m : String) : moduleText (moduleBytes m) = some m := by
  have : (⟨(moduleBytes m).toArray⟩ : ByteArray) = m.toUTF8 := by simp [moduleBytes]
  simp [moduleText, this, String.fromUTF8?, m.isValidUTF8]

theorem moduleBytes_of_moduleText {b : List UInt8} {m : String} (h : moduleText b = some m) :
    moduleBytes m = b := by
  simp only [moduleText, String.fromUTF8?] at h
  split at h
  · cases h; simp [moduleBytes]
  · cases h

theorem retractField_embed (l : Loc) (f : Wax.Field) (h : fieldSpliceFree f = true) :
    retractField (embedField l f) = some (normField f) := by
  cases f with
  | types g =>
    simp only [fieldSpliceFree, List.all_eq_true] at h
    simp only [retractField, embedField, normField]
    rw [mapM_map_id g (fun d hd => retractTypeDef_embed l d (h d hd))]
    rfl
  | typeAlias x t => simp [retractField, embedField, normField, retractValType_embed, ident]
  | func x t s lb body as =>
    cases t <;> cases lb <;>
      simp [retractField, embedField, normField, retractInstrs_embed,
        retractAttributes_embed', retractOptFuncType_embed, ident]
  | global x m t init as =>
    simp [retractField, embedField, normField, retractInstr_embed,
      retractAttributes_embed', retractOptValType_embed, ident]
  | import_ m d =>
    simp [retractField, embedField, normField, retractImportDecl_embed, moduleText_moduleBytes]
  | importGroup m ds =>
    simp [retractField, embedField, normField, moduleText_moduleBytes,
      mapM_map_of ds fun d _ => retractImportDecl_embed l d]

theorem embedField_norm (l : Loc) (f : Wax.Field) :
    embedField l (normField f) = embedField l f := by
  cases f <;> simp [embedField, normField, embedInstrs_norm, embedInstr_norm,
    Function.comp_def, embedAttribute_norm, embedImportDecl_norm]

theorem retractModule_embedModule (l : Loc) (m : Wax.Module) (h : spliceFree m = true) :
    retractModule (embedModule l m) = some (normModule m) := by
  simp only [spliceFree, List.all_eq_true] at h
  exact mapM_map_of (g := fun f : Located (ModuleField Loc) => retractField f.desc) m
    fun f hf => retractField_embed l f (h f hf)

theorem embedModule_normModule (l : Loc) (m : Wax.Module) :
    embedModule l (normModule m) = embedModule l m := by
  simp [embedModule, normModule, embedField_norm]

theorem normModule_normModule (m : Wax.Module) (h : spliceFree m = true) :
    normModule (normModule m) = normModule m := by
  have h1 := retractModule_embedModule ⟨0, 0⟩ m h
  have h2 : spliceFree (normModule m) = true := by
    simp only [spliceFree, List.all_eq_true, normModule, List.mem_map] at h ⊢
    rintro _ ⟨f, hf, rfl⟩
    cases f with
    | types g => simpa [normField] using h _ hf
    | _ => simp [normField, fieldSpliceFree]
  have h3 := retractModule_embedModule ⟨0, 0⟩ (normModule m) h2
  rw [embedModule_normModule, h1] at h3
  exact (Option.some.inj h3).symm

end Silmaril.Wasm.Wax.Full.Fragment.Proofs
