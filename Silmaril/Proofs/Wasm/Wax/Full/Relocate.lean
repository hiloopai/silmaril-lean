module

public import Silmaril.Wasm.Wax.Full.Relocate.Defs

/-! # Proofs: location erasure is absorbing

See `Silmaril.Wasm.Wax.Full.Relocate.Thms` for the statements. Each syntax class is handled
by one induction; the instruction syntax uses `Instr.rec` (fourteen motives) and module fields
use `ModuleField.rec`.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Relocate.Proofs

open Silmaril.Wasm.Wax.Full

variable (l l' : Loc)

@[simp] theorem relocLocated_fun {α : Type} : relocLocated (α := α) l = fun x => ⟨x.desc, l⟩ :=
  rfl

@[simp] theorem relocIdent_fun : relocIdent l = fun x => ⟨x.desc, l⟩ := rfl

theorem heap (h : HeapType) : relocHeapType l (relocHeapType l' h) = relocHeapType l h := by
  cases h <;> rfl

theorem ref (r : RefType) : relocRefType l (relocRefType l' r) = relocRefType l r := by
  simp [relocRefType, heap]

theorem val (t : ValType) : relocValType l (relocValType l' t) = relocValType l t := by
  cases t <;> simp [relocValType, ref]

theorem func (s : FuncType) : relocFuncType l (relocFuncType l' s) = relocFuncType l s := by
  simp [relocFuncType, val, Function.comp_def, Option.map_map]

theorem storage (t : StorageType) :
    relocStorageType l (relocStorageType l' t) = relocStorageType l t := by
  cases t <;> simp [relocStorageType, val]

theorem field (f : FieldType) : relocFieldType l (relocFieldType l' f) = relocFieldType l f := by
  simp [relocFieldType, storage]

theorem comp (c : CompType) : relocCompType l (relocCompType l' c) = relocCompType l c := by
  cases c <;> simp [relocCompType, func, field, Function.comp_def]

theorem sub (s : SubType) : relocSubType l (relocSubType l' s) = relocSubType l s := by
  simp [relocSubType, comp, Option.map_map, Function.comp_def]

theorem recType (r : RecType) : relocRecType l (relocRecType l' r) = relocRecType l r := by
  simp [relocRecType, sub, Function.comp_def]

theorem cond (c : Cond) : relocCond l (relocCond l' c) = relocCond l c := by
  induction c using Cond.rec (motive_2 := fun cs => relocConds l (relocConds l' cs) = relocConds l cs)
  all_goals simp_all [relocCond, relocConds]

theorem hints (h : Hints) : relocHints l (relocHints l' h) = relocHints l h := by
  simp [relocHints, Option.map_map, Function.comp_def, List.map_map]

theorem cast (c : CastType) : relocCastType l (relocCastType l' c) = relocCastType l c := by
  cases c <;> simp [relocCastType, val, func]

theorem catch_ (c : Catch) : relocCatch l (relocCatch l' c) = relocCatch l c := by
  cases c <;> rfl

theorem onClause (c : OnClause) : relocOnClause l (relocOnClause l' c) = relocOnClause l c := by
  cases c <;> rfl

theorem matchPattern (p : MatchPattern) :
    relocMatchPattern l (relocMatchPattern l' p) = relocMatchPattern l p := by
  cases p <;> simp [relocMatchPattern, ref, Option.map_map, Function.comp_def]

theorem instr (y : Instr Loc) : relocInstr l (relocInstr l' y) = relocInstr l y := by
  apply Instr.rec
    (motive_1 := fun d => relocDesc l (relocDesc l' d) = relocDesc l d)
    (motive_2 := fun y => relocInstr l (relocInstr l' y) = relocInstr l y)
    (motive_3 := fun a => relocArm l (relocArm l' a) = relocArm l a)
    (motive_4 := fun b => relocBlock l (relocBlock l' b) = relocBlock l b)
    (motive_5 := fun o => relocOptInstr l (relocOptInstr l' o) = relocOptInstr l o)
    (motive_6 := fun o => relocOptBlock l (relocOptBlock l' o) = relocOptBlock l o)
    (motive_7 := fun bs => relocNamedBlocks l (relocNamedBlocks l' bs) = relocNamedBlocks l bs)
    (motive_8 := fun as => relocArms l (relocArms l' as) = relocArms l as)
    (motive_9 := fun is => relocInstrs l (relocInstrs l' is) = relocInstrs l is)
    (motive_10 := fun fs => relocInits l (relocInits l' fs) = relocInits l fs)
    (motive_11 := fun as => relocMatchArms l (relocMatchArms l' as) = relocMatchArms l as)
    (motive_12 := fun p => relocIdent l (relocIdent l' p.1) = relocIdent l p.1 ∧
      relocBlock l (relocBlock l' p.2) = relocBlock l p.2)
    (motive_13 := fun p => relocOptInstr l (relocOptInstr l' p.2) = relocOptInstr l p.2)
    (motive_14 := fun p => relocBlock l (relocBlock l' p.2) = relocBlock l p.2)
  all_goals intros
  all_goals
    simp_all [relocInstr, relocDesc, relocArm, relocBlock, relocOptInstr, relocOptBlock,
      relocNamedBlocks, relocArms, relocInstrs, relocInits, relocMatchArms, hints, func, val, ref,
      cast, cond, catch_, onClause, matchPattern, Option.map_map,
      List.map_map, Function.comp_def]

theorem instrs (is : List (Instr Loc)) : relocInstrs l (relocInstrs l' is) = relocInstrs l is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [relocInstrs, instr, ih]

theorem optInstr (o : Option (Instr Loc)) :
    relocOptInstr l (relocOptInstr l' o) = relocOptInstr l o := by
  cases o <;> simp [relocOptInstr, instr]

theorem attr (a : Attribute) : relocAttribute l (relocAttribute l' a) = relocAttribute l a := by
  simp [relocAttribute, optInstr, cond, Option.map_map, Function.comp_def]

theorem importDecl (d : Located ImportDecl) :
    relocImportDecl l (relocImportDecl l' d) = relocImportDecl l d := by
  rcases d with ⟨⟨x, k, as⟩, ld⟩
  cases k <;> simp [relocImportDecl, relocImportKind, attr, func, val, ref, Option.map_map,
    Function.comp_def]

theorem dataElem (d : DataElem) : relocDataElem l (relocDataElem l' d) = relocDataElem l d := by
  cases d <;> simp [relocDataElem, storage, Function.comp_def]

theorem dataMode (d : DataMode Loc) : relocDataMode l (relocDataMode l' d) = relocDataMode l d := by
  cases d <;> simp [relocDataMode, instr]

theorem elemMode (d : ElemMode Loc) : relocElemMode l (relocElemMode l' d) = relocElemMode l d := by
  cases d <;> simp [relocElemMode, instr]

theorem moduleField (f : ModuleField Loc) : relocField l (relocField l' f) = relocField l f := by
  apply ModuleField.rec
    (motive_1 := fun f => relocField l (relocField l' f) = relocField l f)
    (motive_2 := fun b => relocFieldBlock l (relocFieldBlock l' b) = relocFieldBlock l b)
    (motive_3 := fun o => relocOptFieldBlock l (relocOptFieldBlock l' o) = relocOptFieldBlock l o)
    (motive_4 := fun fs => relocLocatedFields l (relocLocatedFields l' fs) = relocLocatedFields l fs)
    (motive_5 := fun f => relocLocatedField l (relocLocatedField l' f) = relocLocatedField l f)
  all_goals intros
  all_goals
    simp_all [relocField, relocFieldBlock, relocOptFieldBlock, relocLocatedFields,
      relocLocatedField, recType, val, func, ref, instrs, instr, optInstr, attr, importDecl,
      dataElem, cond, relocMemData, dataMode, elemMode, Option.map_map, List.map_map,
      Function.comp_def]

theorem module (m : Module Loc) : relocModule l (relocModule l' m) = relocModule l m := by
  induction m with
  | nil => rfl
  | cons f m ih =>
    simp only [relocModule] at ih ⊢
    rcases f with ⟨f, lf⟩
    simp [relocLocatedFields, relocLocatedField, moduleField, ih]

end Silmaril.Wasm.Wax.Full.Relocate.Proofs
