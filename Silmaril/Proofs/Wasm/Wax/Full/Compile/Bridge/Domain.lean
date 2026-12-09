module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Domain.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Opcode.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Module
import Mathlib.Tactic.CasesM

public section

/-! # Bridge: the independent domain predicate is the projection's domain -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Bridge

variable {α β : Type}

@[simp] theorem exists_bind_ok {x : Res α} {f : α → Res β} :
    (∃ b, (x >>= f) = .ok b) ↔ ∃ a, x = .ok a ∧ ∃ b, f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem exists_ok_iff {x : Res α} : (∃ a, x = .ok a) ↔ x.isOk = true := by
  cases x <;> simp [Except.isOk, Except.toBool]

theorem exists_mapRes {f : α → Res β} :
    ∀ (as : List α), (∃ bs, mapRes f as = .ok bs) ↔ ∀ a ∈ as, ∃ b, f a = .ok b
  | [] => by simp [mapRes]
  | a :: as => by
    simp only [mapRes, exists_bind_ok, ok_eq_ok, exists_eq', and_true, List.mem_cons,
      forall_eq_or_imp]
    rw [← exists_mapRes as]
    constructor
    · rintro ⟨b, hb, bs, hbs⟩; exact ⟨⟨b, hb⟩, bs, hbs⟩
    · rintro ⟨⟨b, hb⟩, bs, hbs⟩; exact ⟨b, hb, bs, hbs⟩

theorem exists_optRes {f : α → Res β} (o : Option α) :
    (∃ b, optRes f o = .ok b) ↔ ∀ a ∈ o, ∃ b, f a = .ok b := by
  cases o <;> simp [optRes]

@[simp] theorem exists_toCoreIdx {k : Silmaril.Wasm.IndexKind} {w : String} {n : Nat} :
    (∃ i : Silmaril.Wasm.Idx k, toCoreIdx w n = .ok i) ↔ idxOk n = true := by
  unfold toCoreIdx idxOk; split <;> simp_all

@[simp] theorem exists_toCoreFin {N : Nat} {w : String} {n : Nat} :
    (∃ i : Fin N, toCoreFin w n = .ok i) ↔ n < N := by
  unfold toCoreFin; split <;> simp_all

@[simp] theorem exists_toCoreLane {l : Nat} :
    (∃ i, toCoreLane l = .ok i) ↔ laneOk l = true := by
  simp [toCoreLane, laneOk]

@[simp] theorem exists_toCoreHeap {t : Target.HeapType Nat} :
    (∃ h, toCoreHeap t = .ok h) ↔ heapOk t = true := by
  cases t <;> simp [toCoreHeap, heapOk]

@[simp] theorem exists_toCoreRef {t : Target.RefType Nat} :
    (∃ r, toCoreRef t = .ok r) ↔ refOk t = true := by
  simp [toCoreRef, refOk]

@[simp] theorem exists_toCoreVal {t : Target.BValType} :
    (∃ v, toCoreVal t = .ok v) ↔ valOk t = true := by
  cases t with
  | «alias» a => exact nomatch a
  | _ => simp [toCoreVal, valOk]

@[simp] theorem exists_toCoreStorage {t : Target.BStorageType} :
    (∃ v, toCoreStorage t = .ok v) ↔ storageOk t = true := by
  rcases t with t | (_ | _) <;> simp [toCoreStorage, storageOk]

@[simp] theorem exists_toCoreField {t : Target.BFieldType} :
    (∃ v, toCoreField t = .ok v) ↔ fieldOk t = true := by
  simp [toCoreField, fieldOk]

theorem exists_unannotated {w : String} {f : α → Res β} (p : Option String × α) :
    (∃ b, (do f (← unannotated w p)) = .ok b) ↔ p.1.isNone = true ∧ ∃ b, f p.2 = .ok b := by
  obtain ⟨_ | _, a⟩ := p <;> simp [unannotated]

theorem exists_mapRes_unannotated {w : String} {f : α → Res β} {g : α → Bool}
    (h : ∀ a, (∃ b, f a = .ok b) ↔ g a = true) :
    ∀ (l : List (Option String × α)),
      (∃ bs, mapRes (fun p => do f (← unannotated w p)) l = .ok bs) ↔
        l.all (fun p => p.1.isNone && g p.2) = true
  | [] => by simp [mapRes]
  | p :: l => by
    have ih := exists_mapRes_unannotated (w := w) h l
    obtain ⟨_ | _, a⟩ := p
    · simp only [mapRes, exists_bind_ok, unannotated, ok_eq_ok, exists_eq', and_true,
        List.all_cons, Option.isNone_none, Bool.true_and, Bool.and_eq_true, ← h, ← ih]
      constructor
      · rintro ⟨b, hb, bs, hbs⟩; exact ⟨⟨b, hb⟩, bs, hbs⟩
      · rintro ⟨⟨b, hb⟩, bs, hbs⟩; exact ⟨b, hb, bs, hbs⟩
    · simp [mapRes, unannotated]

theorem exists_mapRes_all {f : α → Res β} {g : α → Bool}
    (h : ∀ a, (∃ b, f a = .ok b) ↔ g a = true) (l : List α) :
    (∃ bs, mapRes f l = .ok bs) ↔ l.all g = true := by
  simp [exists_mapRes, h]

@[simp] theorem exists_toCoreComp {t : Target.BCompType} :
    (∃ c, toCoreComp t = .ok c) ↔ compOk t = true := by
  cases t with
  | func f =>
    simp only [toCoreComp, toCoreFunc, exists_bind_ok, ok_eq_ok, exists_eq', and_true, compOk,
      Bool.and_eq_true]
    rw [← exists_mapRes_unannotated (w := "parameter name") (g := valOk)
        (fun _ => exists_toCoreVal), ← exists_mapRes_all (g := valOk) (fun _ => exists_toCoreVal)]
    constructor
    · rintro ⟨a, ha, b, hb⟩; exact ⟨⟨a, ha⟩, b, hb⟩
    · rintro ⟨⟨a, ha⟩, b, hb⟩; exact ⟨a, ha, b, hb⟩
  | struct fs =>
    simp only [toCoreComp, exists_bind_ok, ok_eq_ok, exists_eq', and_true, compOk,
      exists_mapRes_unannotated (w := "field name") (fun _ => exists_toCoreField)]
  | array f => simp [toCoreComp, compOk]
  | cont _ => simp [toCoreComp, compOk]

@[simp] theorem exists_toCoreSub {t : Target.BSubType} :
    (∃ s, toCoreSub t = .ok s) ↔ subOk t = true := by
  obtain ⟨c, sup, fin, d, ds⟩ := t
  rcases d with _ | d <;> rcases ds with _ | ds <;> rcases sup with _ | x <;>
    simp [toCoreSub, subOk]

@[simp] theorem exists_toCoreRec {t : Target.BRecType} :
    (∃ r, toCoreRec t = .ok r) ↔ recOk t = true := by
  simp only [toCoreRec, exists_bind_ok, ok_eq_ok, exists_eq', and_true, recOk,
    exists_mapRes_unannotated (w := "type name") (fun _ => exists_toCoreSub)]

@[simp] theorem exists_toCoreLimits {l : Target.Limits} :
    (∃ c, toCoreLimits l = .ok c) ↔ limitsOk l = true := by
  obtain ⟨mn, mx, a, ps, sh⟩ := l
  cases sh <;> cases ps <;>
    simp [toCoreLimits, limitsOk, exists_optRes, Option.all_eq_true]

@[simp] theorem exists_toCoreMem {l : Target.Limits} :
    (∃ c, toCoreMem l = .ok c) ↔ limitsOk l = true := by
  simp only [toCoreMem, exists_bind_ok, ← exists_toCoreLimits]
  constructor
  · rintro ⟨a, h, -⟩; exact ⟨a, h⟩
  · rintro ⟨a, h⟩; exact ⟨a, h, _, rfl⟩

@[simp] theorem exists_toCoreTableType {t : Target.TableType Nat} :
    (∃ c, toCoreTableType t = .ok c) ↔ tableTypeOk t = true := by
  simp only [toCoreTableType, exists_bind_ok, tableTypeOk, Bool.and_eq_true,
    ← exists_toCoreLimits, ← exists_toCoreRef]
  constructor
  · rintro ⟨a, h, r, hr, -⟩; exact ⟨⟨a, h⟩, r, hr⟩
  · rintro ⟨⟨a, h⟩, r, hr⟩; exact ⟨a, h, r, hr, _, rfl⟩

@[simp] theorem exists_toCoreGlobalType {t : Target.BGlobalType} :
    (∃ c, toCoreGlobalType t = .ok c) ↔ globalTypeOk t = true := by
  simp [toCoreGlobalType, globalTypeOk]

@[simp] theorem exists_toCoreBlockType {t : Option (Target.BlockType Target.Spelling.binary)} :
    (∃ c, toCoreBlockType t = .ok c) ↔ blockTypeOk t = true := by
  rcases t with _ | (_ | _) <;> simp [toCoreBlockType, blockTypeOk]

@[simp] theorem exists_toCoreCatch {t : Target.Catch Target.Spelling.binary} :
    (∃ c, toCoreCatch t = .ok c) ↔ catchOk t = true := by
  cases t <;> simp [toCoreCatch, catchOk]

theorem alignOk_iff (n : Nat) :
    alignOk n = true ↔ n ≠ 0 ∧ 2 ^ Nat.log2 n = n ∧ Nat.log2 n < 64 := by
  simp only [alignOk, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(Nat.two_pow_pos a).ne', by rw [Nat.log2_two_pow], by rw [Nat.log2_two_pow]; exact ha⟩
  · rintro ⟨-, h, h'⟩; exact ⟨_, h', h⟩

@[simp] theorem exists_toCoreMemArg {m : Target.MemArg} :
    (∃ a, toCoreMemArg m = .ok a) ↔ memArgOk m = true := by
  simp only [toCoreMemArg, memArgOk, Bool.and_eq_true, alignOk_iff, decide_eq_true_eq]
  split <;> simp_all

@[simp] theorem exists_toCoreV128 {v : ByteArray} :
    (∃ b, toCoreV128 v = .ok b) ↔ v.size = 16 := by
  unfold toCoreV128; split <;> simp_all

theorem opcodeAgrees_exists {κ : Type} {c : Option κ} {r : Res Silmaril.Wasm.Instr}
    {R : κ → Silmaril.Wasm.Instr → Prop} (h : OpcodeAgrees c r R) :
    (∃ i, r = .ok i) ↔ c.isSome = true := by
  unfold OpcodeAgrees at h
  split at h <;> simp_all


/-! ## Instructions -/

theorem exists_toCoreInstrs_of (l : List Target.BInstr)
    (ih : ∀ t ∈ l, (∃ i, toCoreInstr t = .ok i) ↔ inCore t = true) :
    (∃ is, toCoreInstrs l = .ok is) ↔ inCoreList l = true := by
  induction l with
  | nil => simp [toCoreInstrs, inCoreList]
  | cons t ts ihl =>
    simp only [toCoreInstrs, exists_bind_ok, ok_eq_ok, exists_eq', and_true, inCoreList,
      Bool.and_eq_true, ← ih t (by simp), ← ihl (fun j hj => ih j (by simp [hj]))]
    constructor
    · rintro ⟨a, ha, b, hb⟩; exact ⟨⟨a, ha⟩, b, hb⟩
    · rintro ⟨⟨a, ha⟩, b, hb⟩; exact ⟨a, ha, b, hb⟩

set_option maxHeartbeats 2000000 in
theorem exists_toCoreInstr_lt : ∀ (n : Nat) (t : Target.BInstr), sizeOf t < n →
    ((∃ i, toCoreInstr t = .ok i) ↔ inCore t = true)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, hn => by
    have ih : ∀ (l : List Target.BInstr), sizeOf l < sizeOf t →
        ((∃ is, toCoreInstrs l = .ok is) ↔ inCoreList l = true) := fun l hl =>
      exists_toCoreInstrs_of l fun j hj => exists_toCoreInstr_lt n j
        (by have := List.sizeOf_lt_of_mem hj; omega)
    cases t
    case ifAnnotation c _ _ => exact (c : Empty).elim
    case sugar w _ _ => exact (w : Empty).elim
    case block lb bt b =>
      cases lb
      simp only [toCoreInstr, inCore, exists_bind_ok, ok_eq_ok, exists_eq', and_true,
        Bool.and_eq_true, ← exists_toCoreBlockType, ← ih b (by simp; omega)]
      constructor
      · rintro ⟨a, ha, b, hb⟩; exact ⟨⟨a, ha⟩, b, hb⟩
      · rintro ⟨⟨a, ha⟩, b, hb⟩; exact ⟨a, ha, b, hb⟩
    case loop lb bt b =>
      cases lb
      simp only [toCoreInstr, inCore, exists_bind_ok, ok_eq_ok, exists_eq', and_true,
        Bool.and_eq_true, ← exists_toCoreBlockType, ← ih b (by simp; omega)]
      constructor
      · rintro ⟨a, ha, b, hb⟩; exact ⟨⟨a, ha⟩, b, hb⟩
      · rintro ⟨⟨a, ha⟩, b, hb⟩; exact ⟨a, ha, b, hb⟩
    case «if» lb bt c e =>
      cases lb
      simp only [toCoreInstr, inCore, exists_bind_ok, ok_eq_ok, exists_eq', and_true,
        Bool.and_eq_true, ← exists_toCoreBlockType, ← ih c (by simp; omega),
        ← ih e (by simp; omega)]
      constructor
      · rintro ⟨a, ha, b, hb, c, hc⟩; exact ⟨⟨⟨a, ha⟩, b, hb⟩, c, hc⟩
      · rintro ⟨⟨⟨a, ha⟩, b, hb⟩, c, hc⟩; exact ⟨a, ha, b, hb, c, hc⟩
    case tryTable lb bt cs b =>
      cases lb
      simp only [toCoreInstr, inCore, exists_bind_ok, ok_eq_ok, exists_eq', and_true,
        Bool.and_eq_true, ← exists_toCoreBlockType, ← ih b (by simp; omega),
        ← exists_mapRes_all (fun _ => exists_toCoreCatch)]
      constructor
      · rintro ⟨a, ha, b, hb, c, hc⟩; exact ⟨⟨⟨a, ha⟩, b, hb⟩, c, hc⟩
      · rintro ⟨⟨⟨a, ha⟩, b, hb⟩, c, hc⟩; exact ⟨a, ha, b, hb, c, hc⟩
    case unOp op => exact opcodeAgrees_exists (unOp_opcode op)
    case vecUnOp op => exact opcodeAgrees_exists (vecUnOp_opcode op)
    case vecBinOp op => exact opcodeAgrees_exists (vecBinOp_opcode op)
    case vecTernOp op => exact opcodeAgrees_exists (vecTernOp_opcode op)
    case vecTest op => exact opcodeAgrees_exists (vecTest_opcode op)
    case vecShift op => exact opcodeAgrees_exists (vecShift_opcode op)
    case vecBitmask s => exact opcodeAgrees_exists (vecBitmask_opcode s)
    case vecExtract s g l =>
      simp only [toCoreInstr, inCore]
      split <;> rename_i hc
      · rcases s <;> rcases g with _ | (_ | _) <;>
          simp_all [extractHasOpcode, Silmaril.Wasm.Wax.Full.Binary.vecExtractCode]
      · rcases s <;> rcases g with _ | (_ | _) <;>
          simp_all [extractHasOpcode, Silmaril.Wasm.Wax.Full.Binary.vecExtractCode]
    case const c => cases c <;> simp [toCoreInstr, inCore]
    all_goals try cases_type* Target.IntKind Target.NarrowWidth Target.Signage
    all_goals
      simp [toCoreInstr, inCore, exists_mapRes_all (fun _ => exists_toCoreVal),
        exists_optRes, toCoreNarrow, memOk, exists_mapRes, idxOk, and_assoc, Silmaril.Wasm.Wax.Full.Binary.loadSCode, Silmaril.Wasm.Wax.Full.Binary.storeSCode,
        Option.all_eq_true]

theorem exists_toCoreInstr (t : Target.BInstr) :
    (∃ i, toCoreInstr t = .ok i) ↔ inCore t = true :=
  exists_toCoreInstr_lt _ t (Nat.lt_succ_self _)

theorem exists_toCoreInstrs (l : List Target.BInstr) :
    (∃ is, toCoreInstrs l = .ok is) ↔ inCoreList l = true :=
  exists_toCoreInstrs_of l fun t _ => exists_toCoreInstr t


/-! ## Modules -/

@[simp] theorem exists_toCoreExternType {d : Target.ImportDesc} :
    (∃ e, toCoreExternType d = .ok e) ↔ externOk d = true := by
  rcases d with ⟨_ | _, t⟩ | t | l | g | t <;> simp [toCoreExternType, externOk]

@[simp] theorem exists_toCoreImport {i : Target.Import} :
    (∃ c, toCoreImport i = .ok c) ↔ externOk i.desc = true := by
  simp [toCoreImport]

theorem exists_toCoreFuncs : ∀ (ts : List Nat) (cs : List Target.Code),
    (∃ r, toCoreFuncs ts cs = .ok r) ↔
      ts.length = cs.length ∧ ts.all idxOk = true ∧ cs.all codeOk = true
  | [], [] => by simp [toCoreFuncs]
  | [], _ :: _ => by simp [toCoreFuncs]
  | _ :: _, [] => by simp [toCoreFuncs]
  | t :: ts, c :: cs => by
    have ih := exists_toCoreFuncs ts cs
    have hl := exists_mapRes_all (g := valOk) (fun _ => exists_toCoreVal) c.locals
    simp only [toCoreFuncs, exists_bind_ok, ok_eq_ok, exists_eq', and_true, List.length_cons,
      Nat.add_right_cancel_iff, List.all_cons, Bool.and_eq_true, codeOk]
    constructor
    · rintro ⟨a, ha, b, hb, d, hd, r, hr⟩
      obtain ⟨h1, h2, h3⟩ := ih.mp ⟨r, hr⟩
      exact ⟨h1, ⟨exists_toCoreIdx.mp ⟨a, ha⟩, h2⟩,
        ⟨hl.mp ⟨b, hb⟩, (exists_toCoreInstrs _).mp ⟨d, hd⟩⟩, h3⟩
    · rintro ⟨h1, ⟨ht, h2⟩, ⟨hlo, hbo⟩, h3⟩
      obtain ⟨a, ha⟩ := exists_toCoreIdx.mpr ht
      obtain ⟨b, hb⟩ := hl.mpr hlo
      obtain ⟨d, hd⟩ := (exists_toCoreInstrs _).mpr hbo
      obtain ⟨r, hr⟩ := ih.mpr ⟨h1, h2, h3⟩
      exact ⟨a, ha, b, hb, d, hd, r, hr⟩

@[simp] theorem exists_toCoreTable {t : Target.Table} :
    (∃ r, toCoreTable t = .ok r) ↔ tableOk t = true := by
  obtain ⟨ty, init⟩ := t
  cases init <;>
    simp [toCoreTable, tableOk, ← exists_toCoreInstrs, Option.all]

theorem exists_toCoreTables : ∀ (ts : List Target.Table),
    (∃ r, toCoreTables ts = .ok r) ↔ ts.all tableOk = true
  | [] => by simp [toCoreTables]
  | t :: ts => by
    simp only [toCoreTables, exists_bind_ok, ok_eq_ok, exists_eq', and_true, List.all_cons,
      Bool.and_eq_true, ← exists_toCoreTable, ← exists_toCoreTables ts]
    constructor
    · rintro ⟨a, ha, b, hb⟩; exact ⟨⟨a, ha⟩, b, hb⟩
    · rintro ⟨⟨a, ha⟩, b, hb⟩; exact ⟨a, ha, b, hb⟩

@[simp] theorem exists_toCoreGlobal {g : Target.Global} :
    (∃ r, toCoreGlobal g = .ok r) ↔ globalOk g = true := by
  simp only [toCoreGlobal, exists_bind_ok, ok_eq_ok, exists_eq', and_true, globalOk,
    Bool.and_eq_true, ← exists_toCoreGlobalType, ← exists_toCoreInstrs]
  constructor
  · rintro ⟨a, ha, b, hb⟩; exact ⟨⟨a, ha⟩, b, hb⟩
  · rintro ⟨⟨a, ha⟩, b, hb⟩; exact ⟨a, ha, b, hb⟩

@[simp] theorem exists_toCoreExport {e : Target.Export} :
    (∃ r, toCoreExport e = .ok r) ↔ idxOk e.index = true := by
  obtain ⟨n, k, x⟩ := e
  cases k <;> simp [toCoreExport]

@[simp] theorem exists_toCoreElem {e : Target.Elem} :
    (∃ r, toCoreElem e = .ok r) ↔ elemOk e = true := by
  obtain ⟨ty, init, mode⟩ := e
  have hi := exists_mapRes_all (g := inCoreList) (fun l => exists_toCoreInstrs l) init
  cases mode <;> simp [toCoreElem, elemOk, exprsOk, hi, exists_toCoreInstrs, and_assoc]

@[simp] theorem exists_toCoreData {d : Target.Data} :
    (∃ r, toCoreData d = .ok r) ↔ dataOk d = true := by
  obtain ⟨b, mode⟩ := d
  cases mode <;> simp [toCoreData, dataOk, exists_toCoreInstrs]

theorem exists_toCoreModule (t : Target.Module) :
    (∃ m l, toCoreModule t = .ok (m, l)) ↔ inCoreModule t = true := by
  have hTy := exists_mapRes_all (g := recOk) (fun _ => exists_toCoreRec) t.types
  have hIm := exists_mapRes_all (g := (externOk ·.desc)) (fun _ => exists_toCoreImport)
    t.imports
  have hFc := exists_toCoreFuncs t.functions t.code
  have hTb := exists_toCoreTables t.tables
  have hMe := exists_mapRes_all (g := limitsOk) (fun _ => exists_toCoreMem) t.memories
  have hTg := exists_mapRes_all (g := idxOk)
    (fun _ => exists_toCoreIdx (k := .type_) (w := "type index")) t.tags
  have hGl := exists_mapRes_all (g := globalOk) (fun _ => exists_toCoreGlobal) t.globals
  have hEx := exists_mapRes_all (g := (idxOk ·.index)) (fun _ => exists_toCoreExport) t.exports
  have hSt : (∃ s, optRes (toCoreIdx (k := .func) "function index") t.start = .ok s) ↔
      t.start.all idxOk = true := by
    rw [exists_optRes]; cases t.start <;> simp
  have hEl := exists_mapRes_all (g := elemOk) (fun _ => exists_toCoreElem) t.elem
  have hDa := exists_mapRes_all (g := dataOk) (fun _ => exists_toCoreData) t.data
  simp only [inCoreModule, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨m, l, h⟩
    simp only [toCoreModule, bind_eq_ok] at h
    obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, a5, h5, a6, h6, a7, h7, a8, h8, a9, h9, a10, h10,
      a11, h11, -⟩ := h
    obtain ⟨hl, hf, hc⟩ := hFc.mp ⟨_, h3⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTy.mp ⟨_, h1⟩, hIm.mp ⟨_, h2⟩⟩, hl⟩, hf⟩, hc⟩, hTb.mp ⟨_, h4⟩⟩,
      hMe.mp ⟨_, h5⟩⟩, hTg.mp ⟨_, h6⟩⟩, hGl.mp ⟨_, h7⟩⟩, hEx.mp ⟨_, h8⟩⟩, hSt.mp ⟨_, h9⟩⟩,
      hEl.mp ⟨_, h10⟩⟩, hDa.mp ⟨_, h11⟩⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, pl⟩, pf⟩, pc⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩, p9⟩, p10⟩, p11⟩
    obtain ⟨a1, h1⟩ := hTy.mpr p1
    obtain ⟨a2, h2⟩ := hIm.mpr p2
    obtain ⟨a3, h3⟩ := hFc.mpr ⟨pl, pf, pc⟩
    obtain ⟨a4, h4⟩ := hTb.mpr p4
    obtain ⟨a5, h5⟩ := hMe.mpr p5
    obtain ⟨a6, h6⟩ := hTg.mpr p6
    obtain ⟨a7, h7⟩ := hGl.mpr p7
    obtain ⟨a8, h8⟩ := hEx.mpr p8
    obtain ⟨a9, h9⟩ := hSt.mpr p9
    obtain ⟨a10, h10⟩ := hEl.mpr p10
    obtain ⟨a11, h11⟩ := hDa.mpr p11
    exact ⟨_, _, by simp only [toCoreModule, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]; rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge
