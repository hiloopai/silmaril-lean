module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Defs
import Silmaril.Wasm.Binaryen.Exe.FloatEncodeSound

public section

/-! # Bridge: inverse laws for types and immediates

Each law has the shape `toCore… t = .ok c ↔ toTarget… c = t` (or `= .ok t` when the
embedding can fail): the projection and the embedding are inverse partial functions.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Bridge

variable {α β : Type}

@[simp] theorem bind_eq_ok {x : Res α} {f : α → Res β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

@[simp] theorem ok_eq_ok {a b : α} : (Except.ok a : Res α) = .ok b ↔ a = b :=
  ⟨Except.ok.inj, congrArg _⟩

@[simp] theorem error_ne_ok {e : NonRep} {b : α} : (Except.error e : Res α) ≠ .ok b := by
  simp

@[simp] theorem pure_eq_ok {a b : α} : (pure a : Res α) = .ok b ↔ a = b :=
  ⟨Except.ok.inj, congrArg _⟩

theorem toCoreIdx_eq_ok {k : Silmaril.Wasm.IndexKind} {w : String} {n : Nat}
    {i : Silmaril.Wasm.Idx k} : toCoreIdx w n = .ok i ↔ i.toNat = n := by
  unfold toCoreIdx
  split
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; rfl
  · rename_i h
    simp only [error_ne_ok, false_iff]
    intro e; subst e; exact h i.value.isLt

theorem toCoreFin_eq_ok {N : Nat} {w : String} {n : Nat} {i : Fin N} :
    toCoreFin w n = .ok i ↔ i.val = n := by
  unfold toCoreFin
  split
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; rfl
  · rename_i h
    simp only [error_ne_ok, false_iff]
    intro e; subst e; exact h i.isLt

theorem mapRes_eq_ok {f : α → Res β} {g : β → α} (h : ∀ a b, f a = .ok b ↔ g b = a) :
    ∀ (as : List α) (bs : List β), mapRes f as = .ok bs ↔ bs.map g = as
  | [], bs => by cases bs <;> simp [mapRes]
  | a :: as, bs => by
    cases bs with
    | nil => simp [mapRes]
    | cons b bs =>
      simp only [mapRes, bind_eq_ok, ok_eq_ok, List.map_cons, List.cons.injEq]
      constructor
      · rintro ⟨b', hb', bs', hbs', rfl, rfl⟩
        exact ⟨(h _ _).mp hb', (mapRes_eq_ok h as _).mp hbs'⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨b, (h _ _).mpr rfl, bs, (mapRes_eq_ok h _ _).mpr rfl, rfl, rfl⟩

theorem optRes_eq_ok {f : α → Res β} {g : β → α} (h : ∀ a b, f a = .ok b ↔ g b = a) :
    ∀ (a : Option α) (b : Option β), optRes f a = .ok b ↔ b.map g = a
  | none, b => by cases b <;> simp [optRes]
  | some a, b => by
    cases b with
    | none => simp [optRes]
    | some b => simp [optRes, h]

/-! ## Types -/

theorem toCoreHeap_eq_ok {t : Target.HeapType Nat} {h : Silmaril.Wasm.HeapType} :
    toCoreHeap t = .ok h ↔ toTargetHeap h = t := by
  cases h with
  | abstract a => cases a <;> cases t <;> simp [toCoreHeap, toTargetHeap, toTargetAbsHeap]
  | typeIdx i =>
    cases t <;> simp [toCoreHeap, toTargetHeap, toCoreIdx_eq_ok]

theorem toCoreRef_eq_ok {t : Target.RefType Nat} {r : Silmaril.Wasm.RefType} :
    toCoreRef t = .ok r ↔ toTargetRef r = t := by
  obtain ⟨n, h⟩ := r
  obtain ⟨n', h'⟩ := t
  simp only [toCoreRef, toTargetRef, bind_eq_ok, ok_eq_ok, toCoreHeap_eq_ok,
    Target.RefType.mk.injEq]
  constructor
  · rintro ⟨h₁, rfl, he⟩
    cases he
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨h, rfl, rfl⟩

theorem toCoreVal_eq_ok {t : Target.BValType} {v : Silmaril.Wasm.ValType} :
    toCoreVal t = .ok v ↔ toTargetVal v = t := by
  cases t with
  | «alias» a => exact nomatch a
  | _ =>
    rcases v with ((_ | _) | (_ | _)) | (_) | r' <;>
      simp [toCoreVal, toTargetVal, toCoreRef_eq_ok]

theorem toCoreStorage_eq_ok {t : Target.BStorageType} {v : Silmaril.Wasm.StorageType} :
    toCoreStorage t = .ok v ↔ toTargetStorage v = t := by
  rcases t with t | (_ | _) <;> rcases v with v | (_ | _) <;>
    simp [toCoreStorage, toTargetStorage, toCoreVal_eq_ok]

theorem toCoreMut_toTargetMut (m : Silmaril.Wasm.Mutability) : toCoreMut (toTargetMut m) = m := by
  cases m <;> rfl

theorem toTargetMut_toCoreMut (b : Bool) : toTargetMut (toCoreMut b) = b := by
  cases b <;> rfl

theorem toCoreField_eq_ok {t : Target.BFieldType} {f : Silmaril.Wasm.FieldType} :
    toCoreField t = .ok f ↔ toTargetField f = t := by
  obtain ⟨m, st⟩ := t
  obtain ⟨m', st'⟩ := f
  simp only [toCoreField, toTargetField, bind_eq_ok, ok_eq_ok, toCoreStorage_eq_ok,
    Target.FieldType.mk.injEq, Silmaril.Wasm.FieldType.mk.injEq]
  constructor
  · rintro ⟨a, rfl, rfl, rfl⟩
    exact ⟨toTargetMut_toCoreMut m, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨st', rfl, toCoreMut_toTargetMut m', rfl⟩

theorem unannotated_eq_ok {w : String} {f : α → Res β} {g : β → α}
    (h : ∀ a b, f a = .ok b ↔ g b = a) (p : Option String × α) (b : β) :
    (do f (← unannotated w p)) = .ok b ↔ (none, g b) = p := by
  obtain ⟨_ | n, a⟩ := p
  · simp [unannotated, h]
  · simp [unannotated]

theorem array_toList_eq {l : List α} {a : Array α} : l.toArray = a ↔ l = a.toList := by
  cases a; simp

theorem toCoreFunc_eq_ok {t : Target.BFuncType} {f : Silmaril.Wasm.FuncType} :
    toCoreFunc t = .ok f ↔ toTargetFunc f = t := by
  obtain ⟨ps, rs⟩ := t
  obtain ⟨ps', rs'⟩ := f
  simp only [toCoreFunc, toTargetFunc, bind_eq_ok, ok_eq_ok, Target.FuncType.mk.injEq,
    array_toList_eq, Silmaril.Wasm.FuncType.mk.injEq]
  rw [← mapRes_eq_ok (unannotated_eq_ok (fun _ _ => toCoreVal_eq_ok)) ps.toList ps',
    ← mapRes_eq_ok (fun _ _ => toCoreVal_eq_ok) rs.toList rs']
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩; exact ⟨_, ha, _, hb, rfl, rfl⟩

theorem toCoreComp_eq_ok {t : Target.BCompType} {c : Silmaril.Wasm.CompositeType} :
    toCoreComp t = .ok c ↔ toTargetComp c = t := by
  cases t <;> cases c <;>
    simp [toCoreComp, toTargetComp, toCoreFunc_eq_ok, toCoreField_eq_ok, array_toList_eq,
      mapRes_eq_ok (unannotated_eq_ok (fun _ _ => toCoreField_eq_ok))]

theorem toCoreSub_eq_ok {t : Target.BSubType} {s : Silmaril.Wasm.SubType} :
    toCoreSub t = .ok s ↔ toTargetSub s = .ok t := by
  obtain ⟨c, sup, fin, desc, descs⟩ := t
  obtain ⟨fin', sups, c'⟩ := s
  rcases desc with _ | d
  · rcases descs with _ | d
    · rcases sup with _ | x
      · rcases sups with _ | ⟨y, _ | ⟨z, l⟩⟩ <;>
          simp [toCoreSub, toTargetSub, toCoreComp_eq_ok]
        grind
      · rcases sups with _ | ⟨y, _ | ⟨z, l⟩⟩ <;>
          simp [toCoreSub, toTargetSub, toCoreComp_eq_ok, toCoreIdx_eq_ok]
        grind
    · rcases sups with _ | ⟨y, _ | ⟨z, l⟩⟩ <;> simp [toCoreSub, toTargetSub]
  · rcases sups with _ | ⟨y, _ | ⟨z, l⟩⟩ <;> simp [toCoreSub, toTargetSub]

theorem mapRes_iff {f : α → Res β} {g : β → Res α} (h : ∀ a b, f a = .ok b ↔ g b = .ok a) :
    ∀ (as : List α) (bs : List β), mapRes f as = .ok bs ↔ mapRes g bs = .ok as
  | [], bs => by cases bs <;> simp [mapRes]
  | a :: as, bs => by
    cases bs with
    | nil => simp [mapRes]
    | cons b bs =>
      simp only [mapRes, bind_eq_ok, ok_eq_ok, List.cons.injEq]
      constructor
      · rintro ⟨b', hb', bs', hbs', rfl, rfl⟩
        exact ⟨a, (h _ _).mp hb', as, (mapRes_iff h as _).mp hbs', rfl, rfl⟩
      · rintro ⟨a', ha', as', has', rfl, rfl⟩
        exact ⟨b, (h _ _).mpr ha', bs, (mapRes_iff h _ _).mpr has', rfl, rfl⟩

theorem toCoreRec_eq_ok {t : Target.BRecType} {r : Silmaril.Wasm.RecType} :
    toCoreRec t = .ok r ↔ toTargetRec r = .ok t := by
  obtain ⟨ts⟩ := r
  have hs : ∀ (p : Option String × Target.BSubType) (s : Silmaril.Wasm.SubType),
      (do toCoreSub (← unannotated "type name" p)) = .ok s ↔
        (do .ok (none, ← toTargetSub s) : Res _) = .ok p := by
    rintro ⟨_ | n, u⟩ s
    · simp [unannotated, toCoreSub_eq_ok]
    · simp [unannotated]
  simp only [toCoreRec, toTargetRec, bind_eq_ok, ok_eq_ok, Silmaril.Wasm.RecType.mk.injEq,
    array_toList_eq]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨t.toList, (mapRes_iff hs _ _).mp hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨ts, (mapRes_iff hs _ _).mpr hl, rfl⟩

theorem toCoreAddr_toTargetAddr (a : Silmaril.Wasm.AddrType) : toCoreAddr (toTargetAddr a) = a := by
  cases a <;> rfl

theorem toTargetAddr_toCoreAddr (a : Target.AddressType) : toTargetAddr (toCoreAddr a) = a := by
  cases a <;> rfl

theorem toCoreLimits_eq_ok {l : Target.Limits} {a : Silmaril.Wasm.AddrType}
    {c : Silmaril.Wasm.Limits} : toCoreLimits l = .ok (a, c) ↔ toTargetLimits a c = l := by
  obtain ⟨mn, mx, adr, ps, sh⟩ := l
  obtain ⟨cmn, cmx⟩ := c
  have hmx : ∀ (o : Option Nat) (p : Option (Fin (2 ^ 64))),
      optRes (toCoreFin "limit") o = .ok p ↔ p.map (·.val) = o :=
    optRes_eq_ok (fun _ _ => toCoreFin_eq_ok)
  cases sh <;> cases ps <;>
    simp only [toCoreLimits, toTargetLimits, Bool.false_eq_true, ↓reduceIte, bind_eq_ok,
      ok_eq_ok, toCoreFin_eq_ok, hmx, Prod.mk.injEq, Silmaril.Wasm.Limits.mk.injEq,
      Target.Limits.mk.injEq, error_ne_ok, reduceCtorEq, and_false, false_and]
  constructor
  · rintro ⟨m, rfl, o, rfl, rfl, rfl, rfl⟩
    simp [toTargetAddr_toCoreAddr]
  · rintro ⟨rfl, rfl, rfl, -, -⟩
    simp [toCoreAddr_toTargetAddr]

theorem toCoreMem_eq_ok {l : Target.Limits} {m : Silmaril.Wasm.MemoryType} :
    toCoreMem l = .ok m ↔ toTargetMem m = l := by
  obtain ⟨a, c⟩ := m
  simp only [toCoreMem, toTargetMem, bind_eq_ok]
  constructor
  · rintro ⟨⟨a', c'⟩, h, he⟩
    cases he
    exact toCoreLimits_eq_ok.mp h
  · intro h
    exact ⟨(a, c), toCoreLimits_eq_ok.mpr h, rfl⟩

theorem toCoreTableType_eq_ok {t : Target.TableType Nat} {c : Silmaril.Wasm.TableType} :
    toCoreTableType t = .ok c ↔ toTargetTableType c = t := by
  obtain ⟨l, r⟩ := t
  obtain ⟨a, cl, e⟩ := c
  simp only [toCoreTableType, toTargetTableType, bind_eq_ok, ok_eq_ok, Target.TableType.mk.injEq]
  constructor
  · rintro ⟨⟨a', c'⟩, h, r', hr, he⟩
    cases he
    exact ⟨toCoreLimits_eq_ok.mp h, toCoreRef_eq_ok.mp hr⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(a, cl), toCoreLimits_eq_ok.mpr rfl, e, toCoreRef_eq_ok.mpr rfl, rfl⟩

theorem toCoreGlobalType_eq_ok {t : Target.BGlobalType} {g : Silmaril.Wasm.GlobalType} :
    toCoreGlobalType t = .ok g ↔ toTargetGlobalType g = t := by
  obtain ⟨m, v⟩ := t
  obtain ⟨m', v'⟩ := g
  simp only [toCoreGlobalType, toTargetGlobalType, bind_eq_ok, ok_eq_ok, toCoreVal_eq_ok,
    Target.GlobalType.mk.injEq, Silmaril.Wasm.GlobalType.mk.injEq]
  constructor
  · rintro ⟨a, rfl, rfl, rfl⟩
    exact ⟨toTargetMut_toCoreMut m, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨v', rfl, toCoreMut_toTargetMut m', rfl⟩

/-! ## Immediates -/

theorem toCoreBlockType_eq_ok {t : Option (Target.BlockType Target.Spelling.binary)}
    {b : Silmaril.Wasm.BlockType} : toCoreBlockType t = .ok b ↔ toTargetBlockType b = t := by
  rcases t with _ | (u | v) <;> cases b <;>
    simp [toCoreBlockType, toTargetBlockType, toCoreVal_eq_ok, toCoreIdx_eq_ok]

theorem toCoreCatch_eq_ok {t : Target.Catch Target.Spelling.binary} {c : Silmaril.Wasm.Catch} :
    toCoreCatch t = .ok c ↔ toTargetCatch c = t := by
  cases t <;> cases c <;> simp [toCoreCatch, toTargetCatch, toCoreIdx_eq_ok]

theorem toCoreMemArg_eq_ok {m : Target.MemArg} {a : Silmaril.Wasm.MemArg} :
    toCoreMemArg m = .ok a ↔ toTargetMemArg a = .ok m := by
  obtain ⟨off, al⟩ := m
  obtain ⟨e, o⟩ := a
  simp only [toCoreMemArg, toTargetMemArg]
  constructor
  · intro h
    split at h
    · rename_i hc
      simp only [bind_eq_ok, ok_eq_ok] at h
      obtain ⟨o', ho, he⟩ := h
      cases he
      have := toCoreFin_eq_ok.mp ho
      simp only [hc.2.2, ↓reduceIte, ok_eq_ok, Target.MemArg.mk.injEq]
      exact ⟨this, hc.2.1⟩
    · simp at h
  · intro h
    split at h
    · rename_i hc
      simp only [ok_eq_ok, Target.MemArg.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hpos : 2 ^ e.val ≠ 0 := (Nat.two_pow_pos _).ne'
      have hcond : 2 ^ e.val ≠ 0 ∧ 2 ^ Nat.log2 (2 ^ e.val) = 2 ^ e.val ∧
          Nat.log2 (2 ^ e.val) < 64 := by
        rw [Nat.log2_two_pow]; exact ⟨hpos, rfl, hc⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      simp only [bind_eq_ok, ok_eq_ok, Silmaril.Wasm.MemArg.mk.injEq]
      exact ⟨o, toCoreFin_eq_ok.mpr rfl, Fin.ext Nat.log2_two_pow, rfl⟩
    · simp at h

theorem littleEndian_lt (l : List UInt8) :
    Silmaril.Wasm.Binary.littleEndian l < 256 ^ l.length := by
  induction l with
  | nil => simp [Silmaril.Wasm.Binary.littleEndian]
  | cons b bs ih =>
    simp only [Silmaril.Wasm.Binary.littleEndian, List.length_cons, Nat.pow_succ]
    have hb := b.toNat_lt
    have : 2 ^ 8 * Silmaril.Wasm.Binary.littleEndian bs + 2 ^ 8 ≤ 2 ^ 8 * 256 ^ bs.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    simp only [Nat.reducePow] at this hb ⊢
    omega

theorem encLE_littleEndian (l : List UInt8) :
    Silmaril.Wasm.Binaryen.Exe.encLE l.length (Silmaril.Wasm.Binary.littleEndian l) = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, Silmaril.Wasm.Binaryen.Exe.encLE,
      Silmaril.Wasm.Binary.littleEndian, List.cons.injEq]
    have hb := b.toNat_lt
    constructor
    · apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']
      omega
    · have : (b.toNat + 2 ^ 8 * Silmaril.Wasm.Binary.littleEndian bs) / 256 =
          Silmaril.Wasm.Binary.littleEndian bs := by omega
      rw [this, ih]

theorem toCoreV128_eq_ok {v : ByteArray} {b : BitVec 128} :
    toCoreV128 v = .ok b ↔ toTargetV128 b = v := by
  obtain ⟨⟨l⟩⟩ := v
  unfold toCoreV128 toTargetV128
  have hlen := Silmaril.Wasm.Binaryen.Exe.encLE_length 16 b.toNat
  constructor
  · intro h
    split at h
    · rename_i hs
      simp only [ok_eq_ok] at h
      subst h
      simp only [ByteArray.size, List.size_toArray] at hs
      simp only [BitVec.toNat_ofNat, ByteArray.mk.injEq]
      have hlt : Silmaril.Wasm.Binary.littleEndian l < 2 ^ 128 := by
        have := littleEndian_lt l
        rw [hs] at this
        simpa using this
      rw [Nat.mod_eq_of_lt hlt, ← hs]
      exact congrArg List.toArray (encLE_littleEndian l)
    · simp at h
  · intro h
    cases h
    simp only [ByteArray.size, List.size_toArray, hlen, ↓reduceIte, ok_eq_ok]
    rw [Silmaril.Wasm.Binaryen.Exe.littleEndian_encLE 16 _ (by simpa using b.isLt)]
    simp

/-! ## Computational forms -/

section
open Silmaril.Wasm (Idx IndexKind)

@[simp] theorem toCoreIdx_toNat {k : IndexKind} (w : String) (i : Idx k) :
    toCoreIdx w i.toNat = .ok i := toCoreIdx_eq_ok.mpr rfl

@[simp] theorem toCoreFin_val {N : Nat} (w : String) (i : Fin N) :
    toCoreFin w i.val = .ok i := toCoreFin_eq_ok.mpr rfl

@[simp] theorem toCoreHeap_toTargetHeap (h : Silmaril.Wasm.HeapType) :
    toCoreHeap (toTargetHeap h) = .ok h := toCoreHeap_eq_ok.mpr rfl

@[simp] theorem toCoreRef_toTargetRef (r : Silmaril.Wasm.RefType) :
    toCoreRef (toTargetRef r) = .ok r := toCoreRef_eq_ok.mpr rfl

@[simp] theorem toCoreVal_toTargetVal (v : Silmaril.Wasm.ValType) :
    toCoreVal (toTargetVal v) = .ok v := toCoreVal_eq_ok.mpr rfl

@[simp] theorem toCoreBlockType_toTargetBlockType (b : Silmaril.Wasm.BlockType) :
    toCoreBlockType (toTargetBlockType b) = .ok b := toCoreBlockType_eq_ok.mpr rfl

@[simp] theorem toCoreV128_toTargetV128 (b : BitVec 128) :
    toCoreV128 (toTargetV128 b) = .ok b := toCoreV128_eq_ok.mpr rfl

@[simp] theorem mapRes_toCoreCatch (cs : List Silmaril.Wasm.Catch) :
    mapRes toCoreCatch (cs.map toTargetCatch) = .ok cs :=
  (mapRes_eq_ok (fun _ _ => toCoreCatch_eq_ok) _ _).mpr rfl

@[simp] theorem mapRes_toCoreIdx {k : IndexKind} (w : String) (ls : List (Idx k)) :
    mapRes (toCoreIdx w) (ls.map (·.toNat)) = .ok ls :=
  (mapRes_eq_ok (fun _ _ => toCoreIdx_eq_ok) _ _).mpr rfl

@[simp] theorem optRes_mapRes_toCoreVal (ts : Option (List Silmaril.Wasm.ValType)) :
    optRes (mapRes toCoreVal) (ts.map (·.map toTargetVal)) = .ok ts :=
  (optRes_eq_ok (mapRes_eq_ok (fun _ _ => toCoreVal_eq_ok)) _ _).mpr rfl

theorem toCoreMemArg_of_toTargetMemArg {a : Silmaril.Wasm.MemArg} {m : Target.MemArg}
    (h : toTargetMemArg a = .ok m) : toCoreMemArg m = .ok a := toCoreMemArg_eq_ok.mpr h

@[simp] theorem toCoreLanes_toTargetLanes (ls : List Silmaril.Wasm.LaneIdx) :
    toCoreLanes (toTargetLanes ls) = ls := by
  simp only [toCoreLanes, toTargetLanes, List.map_map]
  conv_rhs => rw [← List.map_id ls]
  exact List.map_congr_left fun _ _ => rfl

@[simp] theorem toTargetLanes_toCoreLanes (v : ByteArray) :
    toTargetLanes (toCoreLanes v) = v := by
  obtain ⟨⟨l⟩⟩ := v
  simp only [toCoreLanes, toTargetLanes, List.map_map, ByteArray.mk.injEq]
  congr 1
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun _ _ => rfl

@[simp] theorem toCoreSign_toTargetSign (s : Silmaril.Wasm.Signedness) :
    toCoreSign (toTargetSign s) = s := by cases s <;> rfl

@[simp] theorem toTargetSign_toCoreSign (s : Target.Signage) :
    toTargetSign (toCoreSign s) = s := by cases s <;> rfl

@[simp] theorem map_toCoreSign_toTargetSign (s : Option Silmaril.Wasm.Signedness) :
    (s.map toTargetSign).map toCoreSign = s := by cases s <;> simp

@[simp] theorem map_toTargetSign_toCoreSign (s : Option Target.Signage) :
    (s.map toCoreSign).map toTargetSign = s := by cases s <;> simp

@[simp] theorem toCoreLaneWidth_toTargetLaneWidth (w : Silmaril.Wasm.PackSize) :
    toCoreLaneWidth (toTargetLaneWidth w) = w := by cases w <;> rfl

@[simp] theorem toTargetLaneWidth_toCoreLaneWidth (w : Target.LaneWidth) :
    toTargetLaneWidth (toCoreLaneWidth w) = w := by cases w <;> rfl

@[simp] theorem toCoreShape_toTargetShape (s : Silmaril.Wasm.Shape) :
    toCoreShape (toTargetShape s) = s := by rcases s with (_ | _ | _ | _) | (_ | _) <;> rfl

@[simp] theorem toTargetShape_toCoreShape (s : Target.VecShape) :
    toTargetShape (toCoreShape s) = s := by cases s <;> rfl

@[simp] theorem toCoreShape_toTargetIntShape (s : Silmaril.Wasm.IntShape) :
    toCoreShape (toTargetIntShape s) = .int s := by cases s <;> rfl

@[simp] theorem toCoreShape_toTargetFloatShape (s : Silmaril.Wasm.FloatShape) :
    toCoreShape (toTargetFloatShape s) = .float s := by cases s <;> rfl

@[simp] theorem kindFloatShape_floatShapeKind (s : Silmaril.Wasm.FloatShape) :
    kindFloatShape (floatShapeKind s) = s := by cases s <;> rfl

theorem toTargetHeap_injective : Function.Injective toTargetHeap := by
  intro a b h
  have := (toCoreHeap_toTargetHeap a).symm.trans (h ▸ toCoreHeap_toTargetHeap b)
  exact Except.ok.inj this

end

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge
