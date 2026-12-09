module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Ops
import Mathlib.Tactic.CasesM

public section

/-! # Bridge: the instruction embedding and projection are inverse

`toCoreInstr t = .ok i ↔ toTargetInstr i = .ok t`, by induction on the size of the
instruction, one direction at a time.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Bridge
open Silmaril.Wasm (Instr)

theorem optRes_mapRes_toCoreVal_eq_ok {ts : Option (List Target.BValType)}
    {x : Option (List Silmaril.Wasm.ValType)} :
    optRes (mapRes toCoreVal) ts = .ok x ↔ x.map (·.map toTargetVal) = ts :=
  optRes_eq_ok (mapRes_eq_ok (fun _ _ => toCoreVal_eq_ok)) _ _

theorem mapRes_toCoreIdx_eq_ok {k : Silmaril.Wasm.IndexKind} {w : String} {ls : List Nat}
    {x : List (Silmaril.Wasm.Idx k)} : mapRes (toCoreIdx w) ls = .ok x ↔ x.map (·.toNat) = ls :=
  mapRes_eq_ok (fun _ _ => toCoreIdx_eq_ok) _ _

theorem mapRes_toCoreCatch_eq_ok {cs : List (Target.Catch Target.Spelling.binary)}
    {x : List Silmaril.Wasm.Catch} : mapRes toCoreCatch cs = .ok x ↔ x.map toTargetCatch = cs :=
  mapRes_eq_ok (fun _ _ => toCoreCatch_eq_ok) _ _

theorem toCoreLane_eq_ok {l : Nat} {x : Silmaril.Wasm.LaneIdx} :
    toCoreLane l = .ok x ↔ x.val = l := toCoreFin_eq_ok

/-! ## Core to target to Core -/

theorem core_back_instrs (l : List Instr)
    (ih : ∀ i ∈ l, ∀ t, toTargetInstr i = .ok t → toCoreInstr t = .ok i) :
    ∀ ts, toTargetInstrs l = .ok ts → toCoreInstrs ts = .ok l := by
  induction l with
  | nil => intro ts h; simp only [toTargetInstrs, ok_eq_ok] at h; subst h; rfl
  | cons i is ihl =>
    intro ts h
    simp only [toTargetInstrs, bind_eq_ok, ok_eq_ok] at h
    obtain ⟨t, ht, ts', hts, rfl⟩ := h
    simp only [toCoreInstrs, ih i (by simp) t ht, ihl (fun j hj => ih j (by simp [hj])) ts' hts,
      bind_eq_ok, ok_eq_ok]
    exact ⟨_, rfl, _, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
theorem core_back_lt : ∀ (n : Nat) (i : Instr), sizeOf i < n →
    ∀ t, toTargetInstr i = .ok t → toCoreInstr t = .ok i
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, hn, t, h => by
    have ih : ∀ (l : List Instr), sizeOf l < sizeOf i →
        ∀ ts, toTargetInstrs l = .ok ts → toCoreInstrs ts = .ok l := fun l hl =>
      core_back_instrs l fun j hj => core_back_lt n j
        (by have := List.sizeOf_lt_of_mem hj; omega)
    cases i
    case block bt b =>
      simp only [toTargetInstr, bind_eq_ok, ok_eq_ok] at h
      obtain ⟨b', hb, rfl⟩ := h
      simp [toCoreInstr, ih b (by simp; omega) b' hb]
    case loop bt b =>
      simp only [toTargetInstr, bind_eq_ok, ok_eq_ok] at h
      obtain ⟨b', hb, rfl⟩ := h
      simp [toCoreInstr, ih b (by simp; omega) b' hb]
    case if_ bt c e =>
      simp only [toTargetInstr, bind_eq_ok, ok_eq_ok] at h
      obtain ⟨c', hc, e', he, rfl⟩ := h
      simp [toCoreInstr, ih c (by simp; omega) c' hc, ih e (by simp; omega) e' he]
    case tryTable bt cs b =>
      simp only [toTargetInstr, bind_eq_ok, ok_eq_ok] at h
      obtain ⟨b', hb, rfl⟩ := h
      simp [toCoreInstr, ih b (by simp; omega) b' hb]
    case intUnOp => exact intUn_back h
    case vecIntUnOp => exact vecIntUn_back h
    case vecIntBinOp => exact vecIntBin_back h
    case vecIntRelOp => exact vecIntRel_back h
    case vecExtUnOp => exact vecExtUn_back h
    case vecExtBinOp => exact vecExtBin_back h
    case vecExtTernOp => exact vecExtTern_back h
    case vecNarrow => exact vecNarrow_back h
    case vecConvert => exact vecConvert_back h
    case intBinOp => simp only [toTargetInstr, ok_eq_ok] at h; subst h; exact intBin_back ..
    case intRelOp => simp only [toTargetInstr, ok_eq_ok] at h; subst h; exact intRel_back ..
    case floatUnOp => simp only [toTargetInstr, ok_eq_ok] at h; subst h; exact floatUn_back ..
    case floatBinOp => simp only [toTargetInstr, ok_eq_ok] at h; subst h; exact floatBin_back ..
    case floatRelOp => simp only [toTargetInstr, ok_eq_ok] at h; subst h; exact floatRel_back ..
    case convert => simp only [toTargetInstr, ok_eq_ok] at h; subst h; exact convert_back ..
    case vecFloatUnOp =>
      simp only [toTargetInstr, ok_eq_ok] at h; subst h; exact vecFloatUn_back ..
    case vecFloatBinOp =>
      simp only [toTargetInstr, ok_eq_ok] at h; subst h; exact vecFloatBin_back ..
    case vecFloatRelOp =>
      simp only [toTargetInstr, ok_eq_ok] at h; subst h; exact vecFloatRel_back ..
    case vecLoad op x a =>
      simp only [toTargetInstr, bind_eq_ok, ok_eq_ok] at h
      obtain ⟨m, hm, rfl⟩ := h
      rcases op with _ | (_ | _) | (_ | _) | (_ | _) | (_ | _ | _ | _) | _ | _ <;>
        simp [toTargetVecLoad, toCoreInstr, toCoreMemArg_eq_ok.mpr hm, toCoreVecLoad]
    case vecExtractLane sh g l =>
      simp only [toTargetInstr] at h
      split at h
      · rename_i hc
        simp only [ok_eq_ok] at h
        subst h
        cases g <;> simp_all [toCoreInstr, toCoreLane]
      · simp at h
    case intTestOp ty op =>
      cases op; simp only [toTargetInstr, ok_eq_ok] at h; subst h; exact intTest_back ..
    all_goals try
      cases_type* Silmaril.Wasm.IntType Silmaril.Wasm.FloatType Silmaril.Wasm.PackSize Prod
        Option Silmaril.Wasm.VecUnOp Silmaril.Wasm.VecBinOp Silmaril.Wasm.VecTernOp
        Silmaril.Wasm.VecTestOp Silmaril.Wasm.VecIntTernOp Silmaril.Wasm.VecFloatTernOp
        Silmaril.Wasm.VecShiftOp Silmaril.Wasm.VecSwizzleOp
    all_goals
      simp only [toTargetInstr, bind_eq_ok, ok_eq_ok, toTargetNarrow] at h
      repeat (rcases h with ⟨_, _, h⟩)
      subst_vars
      simp_all [toCoreInstr, toCoreMemArg_eq_ok, toCoreLane, toCoreIntKind, toTargetIntKind,
        toCoreNarrow, optRes, mapRes_eq_ok (fun _ _ => toCoreVal_eq_ok), toCoreVecUn,
        toCoreVecBin, toCoreVecTern, toCoreVecTest, toCoreVecShift, toCoreVecBitmask]

/-! ## Target to Core to target -/

theorem target_back_instrs (l : List Target.BInstr)
    (ih : ∀ t ∈ l, ∀ i, toCoreInstr t = .ok i → toTargetInstr i = .ok t) :
    ∀ is, toCoreInstrs l = .ok is → toTargetInstrs is = .ok l := by
  induction l with
  | nil => intro is h; simp only [toCoreInstrs, ok_eq_ok] at h; subst h; rfl
  | cons t ts ihl =>
    intro is h
    simp only [toCoreInstrs, bind_eq_ok, ok_eq_ok] at h
    obtain ⟨i, hi, is', his, rfl⟩ := h
    simp only [toTargetInstrs, ih t (by simp) i hi, ihl (fun j hj => ih j (by simp [hj])) is' his,
      bind_eq_ok, ok_eq_ok]
    exact ⟨_, rfl, _, rfl, rfl⟩

theorem toTargetVecLoad_toCoreVecLoad (op : Target.VecLoadOp) (x : Nat) (a : Target.MemArg) :
    toTargetVecLoad (toCoreVecLoad op) x a = .vecLoad x op a := by
  cases op <;> rfl

set_option maxHeartbeats 2000000 in
theorem target_back_lt : ∀ (n : Nat) (t : Target.BInstr), sizeOf t < n →
    ∀ i, toCoreInstr t = .ok i → toTargetInstr i = .ok t
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, t, hn, i, h => by
    have ih : ∀ (l : List Target.BInstr), sizeOf l < sizeOf t →
        ∀ is, toCoreInstrs l = .ok is → toTargetInstrs is = .ok l := fun l hl =>
      target_back_instrs l fun j hj => target_back_lt n j
        (by have := List.sizeOf_lt_of_mem hj; omega)
    cases t
    case ifAnnotation c _ _ => exact (c : Empty).elim
    case sugar w _ _ => exact (w : Empty).elim
    case block lb bt b =>
      cases lb
      simp only [toCoreInstr, bind_eq_ok, ok_eq_ok, toCoreBlockType_eq_ok] at h
      obtain ⟨bt', rfl, b', hb, rfl⟩ := h
      simp [toTargetInstr, ih b (by simp; omega) b' hb]
    case loop lb bt b =>
      cases lb
      simp only [toCoreInstr, bind_eq_ok, ok_eq_ok, toCoreBlockType_eq_ok] at h
      obtain ⟨bt', rfl, b', hb, rfl⟩ := h
      simp [toTargetInstr, ih b (by simp; omega) b' hb]
    case «if» lb bt c e =>
      cases lb
      simp only [toCoreInstr, bind_eq_ok, ok_eq_ok, toCoreBlockType_eq_ok] at h
      obtain ⟨bt', rfl, c', hc, e', he, rfl⟩ := h
      simp [toTargetInstr, ih c (by simp; omega) c' hc, ih e (by simp; omega) e' he]
    case tryTable lb bt cs b =>
      cases lb
      simp only [toCoreInstr, bind_eq_ok, ok_eq_ok, toCoreBlockType_eq_ok,
        mapRes_toCoreCatch_eq_ok] at h
      obtain ⟨bt', rfl, cs', rfl, b', hb, rfl⟩ := h
      simp [toTargetInstr, ih b (by simp; omega) b' hb]
    case unOp op => exact unOp_back h
    case binOp op => simp only [toCoreInstr, ok_eq_ok] at h; subst h; exact binOp_back op
    case vecUnOp op => exact vecUn_back h
    case vecBinOp op => exact vecBin_back h
    case vecTernOp op => exact vecTern_back h
    case vecTest op => exact vecTest_back h
    case vecShift op => exact vecShift_back h
    case vecBitmask s => exact vecBitmask_back h
    case vecLoad x op m =>
      simp only [toCoreInstr, bind_eq_ok, ok_eq_ok, toCoreIdx_eq_ok, toCoreMemArg_eq_ok] at h
      obtain ⟨x', rfl, a, ha, rfl⟩ := h
      simp [toTargetInstr, ha, toTargetVecLoad_toCoreVecLoad]
    case vecLoadSplat x w m =>
      simp only [toCoreInstr, bind_eq_ok, ok_eq_ok, toCoreIdx_eq_ok, toCoreMemArg_eq_ok] at h
      obtain ⟨x', rfl, a, ha, rfl⟩ := h
      simp [toTargetInstr, ha, toTargetVecLoad]
    case vecExtract s g l =>
      simp only [toCoreInstr] at h
      split at h
      · rename_i hc
        simp only [bind_eq_ok, ok_eq_ok, toCoreLane_eq_ok] at h
        obtain ⟨l', rfl, rfl⟩ := h
        cases g <;> simp_all [toTargetInstr]
      · simp at h
    case const c =>
      cases c <;> simp only [toCoreInstr, ok_eq_ok] at h <;> subst h <;> rfl
    all_goals try
      cases_type* Target.NumType Target.IntKind Target.NarrowWidth Option
    all_goals
      simp only [toCoreInstr, bind_eq_ok, ok_eq_ok, toCoreIdx_eq_ok, toCoreFin_eq_ok,
        toCoreRef_eq_ok, toCoreHeap_eq_ok, toCoreMemArg_eq_ok, toCoreV128_eq_ok,
        toCoreLane_eq_ok, optRes_mapRes_toCoreVal_eq_ok, mapRes_toCoreIdx_eq_ok, toCoreNarrow,
        reduceCtorEq, false_and, exists_false, and_false] at h
    all_goals
      repeat (rcases h with ⟨_, _, h⟩)
      subst_vars
      simp_all [toTargetInstr, toTargetNarrow, toCoreIntKind, toTargetIntKind, toTargetConvert]


/-! ## The inverse law -/

theorem toCoreInstr_eq_ok (t : Target.BInstr) (i : Instr) :
    toCoreInstr t = .ok i ↔ toTargetInstr i = .ok t :=
  ⟨target_back_lt _ t (Nat.lt_succ_self _) i, core_back_lt _ i (Nat.lt_succ_self _) t⟩

theorem toCoreInstrs_eq_ok (ts : List Target.BInstr) (is : List Instr) :
    toCoreInstrs ts = .ok is ↔ toTargetInstrs is = .ok ts :=
  ⟨target_back_instrs ts (fun t _ i => (toCoreInstr_eq_ok t i).mp) is,
   core_back_instrs is (fun i _ t => (toCoreInstr_eq_ok t i).mpr) ts⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge
