module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs

public section

/-! # Readback of the hint join: ordinals → `hinted` nodes → ordinals

The writer attaches metadata hints to a hint-free body by instruction ordinal
(`Target.attachHints`); the decoder detaches the `hinted` nodes it rebuilt from body
offsets (`Target.detachHints`). On a hint-free body, detaching what was attached gives
the body back and exactly the hints whose ordinals are instructions of the body, in
increasing ordinal order. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target

/-- The hints with ordinals in `[n, k)`. -/
def range (hs : List (Nat × Hints Nat)) (n k : Nat) : List (Nat × Hints Nat) :=
  hs.filter fun p => n ≤ p.1 && p.1 < k



theorem range_self (hs : List (Nat × Hints Nat)) (n : Nat) : range hs n n = [] := by
  simp [range]

theorem range_append {hs : List (Nat × Hints Nat)} (hs_s : HintsSorted hs) {n m k : Nat}
    (h₁ : n ≤ m) (h₂ : m ≤ k) : range hs n m ++ range hs m k = range hs n k := by
  induction hs with
  | nil => simp [range]
  | cons p hs ih =>
    have hs' : HintsSorted hs := (List.pairwise_cons.mp hs_s).2
    have hp : ∀ q ∈ hs, p.1 < q.1 := (List.pairwise_cons.mp hs_s).1
    simp only [range, List.filter_cons] at ih ⊢
    by_cases a : n ≤ p.1 ∧ p.1 < m
    · have : n ≤ p.1 ∧ p.1 < k := ⟨a.1, by omega⟩
      have hm : ¬ m ≤ p.1 := by omega
      simp [a, this, hm, ← ih hs']
    · by_cases b : m ≤ p.1 ∧ p.1 < k
      · have hn : ¬ (n ≤ p.1 ∧ p.1 < m) := a
        have : n ≤ p.1 ∧ p.1 < k := ⟨by omega, b.2⟩
        -- every later hint is above `m`, so none of them falls in `[n, m)`
        have hnil : hs.filter (fun q => decide (n ≤ q.1) && decide (q.1 < m)) = [] := by
          rw [List.filter_eq_nil_iff]; intro q hq; have := hp q hq; simp; omega
        simp [b, this, hnil]
        rw [← ih hs']
        simpa [hnil] using b.1
      · have : ¬ (n ≤ p.1 ∧ p.1 < k) := by omega
        simp [a, b, this, ih hs']

theorem hintAt_range {hs : List (Nat × Hints Nat)} (hs_s : HintsSorted hs) {n k : Nat} (h : n < k) :
    (match hintAt hs n with | some h => [(n, h)] | none => []) ++ range hs (n + 1) k =
      range hs n k := by
  rw [← range_append hs_s (show n ≤ n + 1 by omega) h]
  congr 1
  induction hs with
  | nil => simp [hintAt, range]
  | cons p hs ih =>
    have hs' : HintsSorted hs := (List.pairwise_cons.mp hs_s).2
    have hp : ∀ q ∈ hs, p.1 < q.1 := (List.pairwise_cons.mp hs_s).1
    by_cases e : p.1 = n
    · have hnil : hs.filter (fun q => decide (n ≤ q.1) && decide (q.1 < n + 1)) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq; have := hp q hq; simp; omega
      obtain ⟨o, hh⟩ := p
      simp at e; subst e
      simp [hintAt, range, hnil]
    · have : ¬ (n ≤ p.1 ∧ p.1 < n + 1) := by omega
      simp only [hintAt, range] at ih ⊢
      rw [List.find?_cons_of_neg (by simpa using e)]
      simp [this, ih hs']

mutual
theorem count_instr (hs : List (Nat × Hints Nat)) : ∀ (i : BInstr) (n : Nat),
    n + 1 ≤ (attachInstr hs i n).2
  | .block l t b, n => by simp only [attachInstr]; have := count_list hs b (n + 1); omega
  | .loop l t b, n => by simp only [attachInstr]; have := count_list hs b (n + 1); omega
  | .if l t a e, n => by
      simp only [attachInstr]
      have := count_list hs a (n + 1)
      have := count_list hs e (attachList hs a (n + 1)).2
      omega
  | .tryTable l t cs b, n => by
      simp only [attachInstr]; have := count_list hs b (n + 1); omega
  | .try l t b cs ca, n => by
      simp only [attachInstr]
      have := count_list hs b (n + 1)
      have := count_catches hs cs (attachList hs b (n + 1)).2
      have := count_opt hs ca (attachCatches hs cs (attachList hs b (n + 1)).2).2
      omega
  | .hinted h j, n => by simp only [attachInstr]; exact count_instr hs j n
  | .unreachable, n | .nop, n | .throw _, n | .throwRef, n | .contNew _, n | .contBind _ _, n
  | .suspend _, n | .resume _ _, n | .resumeThrow _ _ _, n | .resumeThrowRef _ _, n
  | .switch _ _, n | .br _, n | .brIf _, n | .brTable _ _, n | .brOnNull _, n
  | .brOnNonNull _, n | .brOnCast _ _ _, n | .brOnCastFail _ _ _, n | .brOnCastDescEq _ _ _, n
  | .brOnCastDescEqFail _ _ _, n | .return, n | .call _, n | .callRef _, n
  | .callIndirect _ _, n | .returnCall _, n | .returnCallRef _, n
  | .returnCallIndirect _ _, n | .drop, n | .select _, n | .localGet _, n | .localSet _, n
  | .localTee _, n | .globalGet _, n | .globalSet _, n | .load _ _ _, n | .loadS _ _ _ _ _, n
  | .store _ _ _, n | .storeS _ _ _ _, n | .atomic _ _ _, n | .atomicFence, n
  | .memorySize _, n | .memoryGrow _, n | .memoryFill _, n | .memoryCopy _ _, n
  | .memoryInit _ _, n | .dataDrop _, n | .tableGet _, n | .tableSet _, n | .tableSize _, n
  | .tableGrow _, n | .tableFill _, n | .tableCopy _ _, n | .tableInit _ _, n | .elemDrop _, n
  | .refNull _, n | .refFunc _, n | .refIsNull, n | .refAsNonNull, n | .refEq, n
  | .refTest _, n | .refCast _, n | .refCastDescEq _, n | .refGetDesc _, n | .structNew _, n
  | .structNewDefault _, n | .structNewDesc _, n | .structNewDefaultDesc _, n
  | .structGet _ _ _, n | .structSet _ _, n | .arrayNew _, n | .arrayNewDefault _, n
  | .arrayNewFixed _ _, n | .arrayNewData _ _, n | .arrayNewElem _ _, n | .arrayGet _ _, n
  | .arraySet _, n | .arrayLen, n | .arrayFill _, n | .arrayCopy _ _, n | .arrayInitData _ _, n
  | .arrayInitElem _ _, n | .refI31, n | .i31Get _, n | .const _, n | .binOp _, n | .unOp _, n
  | .add128, n | .sub128, n | .mulWide _, n | .vecConst _, n | .vecUnOp _, n | .vecBinOp _, n
  | .vecTest _, n | .vecShift _, n | .vecBitmask _, n | .vecTernOp _, n | .vecBitselect, n
  | .vecLoad _ _ _, n | .vecStore _ _, n | .vecLoadLane _ _ _ _, n | .vecStoreLane _ _ _ _, n
  | .vecLoadSplat _ _ _, n | .vecExtract _ _ _, n | .vecReplace _ _, n | .vecSplat _, n
  | .vecShuffle _, n | .i32WrapI64, n | .i64ExtendI32 _, n | .f32DemoteF64, n
  | .f64PromoteF32, n | .externConvertAny, n | .anyConvertExtern, n => by
      simp [attachInstr]
theorem count_list (hs : List (Nat × Hints Nat)) : ∀ (l : List BInstr) (n : Nat),
    n ≤ (attachList hs l n).2
  | [], n => by simp [attachList]
  | i :: is, n => by
      simp only [attachList]
      have := count_instr hs i n
      have := count_list hs is (attachInstr hs i n).2
      omega
theorem count_catches (hs : List (Nat × Hints Nat)) : ∀ (cs : List (Nat × List BInstr)) (n : Nat),
    n ≤ (attachCatches hs cs n).2
  | [], n => by simp [attachCatches]
  | (t, b) :: cs, n => by
      simp only [attachCatches]
      have := count_list hs b n
      have := count_catches hs cs (attachList hs b n).2
      omega
theorem count_opt (hs : List (Nat × Hints Nat)) : ∀ (o : Option (List BInstr)) (n : Nat),
    n ≤ (attachOpt hs o n).2
  | none, n => by simp [attachOpt]
  | some b, n => by simp only [attachOpt]; exact count_list hs b n
end

theorem hint_one {hs : List (Nat × Hints Nat)} (hs_s : HintsSorted hs) (n : Nat) :
    (match hintAt hs n with | some h => [(n, h)] | none => []) = range hs n (n + 1) := by
  have key := hintAt_range hs_s (show n < n + 1 by omega) (k := n + 1)
  rwa [range_self, List.append_nil] at key

theorem range_some {hs : List (Nat × Hints Nat)} (hs_s : HintsSorted hs) {n k : Nat} {h : Hints Nat}
    (hh : hintAt hs n = some h) (hnk : n < k) : range hs n k = (n, h) :: range hs (n + 1) k := by
  have key := hintAt_range hs_s hnk
  rw [hh] at key; simpa using key.symm

theorem range_none {hs : List (Nat × Hints Nat)} (hs_s : HintsSorted hs) {n k : Nat}
    (hh : hintAt hs n = none) (hnk : n < k) : range hs n k = range hs (n + 1) k := by
  have key := hintAt_range hs_s hnk
  rw [hh] at key; simpa using key.symm

mutual
theorem join_instr {hs : List (Nat × Hints Nat)} (hs_s : HintsSorted hs) : ∀ (i : BInstr) (n : Nat),
    HintFree.instr i = true →
    detachInstr (attachInstr hs i n).1 n = (i, (attachInstr hs i n).2, range hs n (attachInstr hs i n).2)
  | .block l t b, n, hf => by
      have ih := join_list hs_s b (n + 1) (by simpa [HintFree.instr] using hf)
      have hc := count_list hs b (n + 1)
      rw [attachInstr]; simp only
      cases hh : hintAt hs n with
      | none => simp only [detachInstr, ih]; rw [range_none hs_s hh (by omega)]
      | some h => simp only [detachInstr, ih]; rw [range_some hs_s hh (by omega)]
  | .loop l t b, n, hf => by
      have ih := join_list hs_s b (n + 1) (by simpa [HintFree.instr] using hf)
      have hc := count_list hs b (n + 1)
      rw [attachInstr]; simp only
      cases hh : hintAt hs n with
      | none => simp only [detachInstr, ih]; rw [range_none hs_s hh (by omega)]
      | some h => simp only [detachInstr, ih]; rw [range_some hs_s hh (by omega)]
  | .tryTable l t cs b, n, hf => by
      have ih := join_list hs_s b (n + 1) (by simpa [HintFree.instr] using hf)
      have hc := count_list hs b (n + 1)
      rw [attachInstr]; simp only
      cases hh : hintAt hs n with
      | none => simp only [detachInstr, ih]; rw [range_none hs_s hh (by omega)]
      | some h => simp only [detachInstr, ih]; rw [range_some hs_s hh (by omega)]
  | .if l t a e, n, hf => by
      simp only [HintFree.instr, Bool.and_eq_true] at hf
      have ih₁ := join_list hs_s a (n + 1) hf.1
      have hc₁ := count_list hs a (n + 1)
      have ih₂ := join_list hs_s e (attachList hs a (n + 1)).2 hf.2
      have hc₂ := count_list hs e (attachList hs a (n + 1)).2
      have hr := range_append hs_s (show n + 1 ≤ (attachList hs a (n + 1)).2 from hc₁) hc₂
      rw [attachInstr]; simp only
      cases hh : hintAt hs n with
      | none =>
        simp only [detachInstr, ih₁, ih₂]; rw [hr, range_none hs_s hh (by omega)]
      | some h =>
        simp only [detachInstr, ih₁, ih₂]; rw [hr, range_some hs_s hh (by omega)]
  | .try l t b cs ca, n, hf => by
      simp only [HintFree.instr, Bool.and_eq_true] at hf
      have ih₁ := join_list hs_s b (n + 1) hf.1.1
      have hc₁ := count_list hs b (n + 1)
      have ih₂ := join_catches hs_s cs (attachList hs b (n + 1)).2 hf.1.2
      have hc₂ := count_catches hs cs (attachList hs b (n + 1)).2
      have ih₃ := join_opt hs_s ca (attachCatches hs cs (attachList hs b (n + 1)).2).2 hf.2
      have hc₃ := count_opt hs ca (attachCatches hs cs (attachList hs b (n + 1)).2).2
      have hr₁ := range_append hs_s hc₂ hc₃
      have hr₂ := range_append hs_s hc₁ (show (attachList hs b (n + 1)).2 ≤
        (attachOpt hs ca (attachCatches hs cs (attachList hs b (n + 1)).2).2).2 by omega)
      rw [attachInstr]; simp only
      cases hh : hintAt hs n with
      | none =>
        simp only [detachInstr, ih₁, ih₂, ih₃, List.append_assoc]
        rw [hr₁, hr₂, range_none hs_s hh (by omega)]
      | some h =>
        simp only [detachInstr, ih₁, ih₂, ih₃, List.append_assoc]
        rw [hr₁, hr₂, range_some hs_s hh (by omega)]
  | .hinted _ _, _, hf => by simp [HintFree.instr] at hf
  | .unreachable, n, _ | .nop, n, _ | .throw _, n, _ | .throwRef, n, _ | .contNew _, n, _
  | .contBind _ _, n, _ | .suspend _, n, _ | .resume _ _, n, _ | .resumeThrow _ _ _, n, _
  | .resumeThrowRef _ _, n, _ | .switch _ _, n, _ | .br _, n, _ | .brIf _, n, _
  | .brTable _ _, n, _ | .brOnNull _, n, _ | .brOnNonNull _, n, _ | .brOnCast _ _ _, n, _
  | .brOnCastFail _ _ _, n, _ | .brOnCastDescEq _ _ _, n, _ | .brOnCastDescEqFail _ _ _, n, _
  | .return, n, _ | .call _, n, _ | .callRef _, n, _ | .callIndirect _ _, n, _
  | .returnCall _, n, _ | .returnCallRef _, n, _ | .returnCallIndirect _ _, n, _ | .drop, n, _
  | .select _, n, _ | .localGet _, n, _ | .localSet _, n, _ | .localTee _, n, _
  | .globalGet _, n, _ | .globalSet _, n, _ | .load _ _ _, n, _ | .loadS _ _ _ _ _, n, _
  | .store _ _ _, n, _ | .storeS _ _ _ _, n, _ | .atomic _ _ _, n, _ | .atomicFence, n, _
  | .memorySize _, n, _ | .memoryGrow _, n, _ | .memoryFill _, n, _ | .memoryCopy _ _, n, _
  | .memoryInit _ _, n, _ | .dataDrop _, n, _ | .tableGet _, n, _ | .tableSet _, n, _
  | .tableSize _, n, _ | .tableGrow _, n, _ | .tableFill _, n, _ | .tableCopy _ _, n, _
  | .tableInit _ _, n, _ | .elemDrop _, n, _ | .refNull _, n, _ | .refFunc _, n, _
  | .refIsNull, n, _ | .refAsNonNull, n, _ | .refEq, n, _ | .refTest _, n, _ | .refCast _, n, _
  | .refCastDescEq _, n, _ | .refGetDesc _, n, _ | .structNew _, n, _
  | .structNewDefault _, n, _ | .structNewDesc _, n, _ | .structNewDefaultDesc _, n, _
  | .structGet _ _ _, n, _ | .structSet _ _, n, _ | .arrayNew _, n, _ | .arrayNewDefault _, n, _
  | .arrayNewFixed _ _, n, _ | .arrayNewData _ _, n, _ | .arrayNewElem _ _, n, _
  | .arrayGet _ _, n, _ | .arraySet _, n, _ | .arrayLen, n, _ | .arrayFill _, n, _
  | .arrayCopy _ _, n, _ | .arrayInitData _ _, n, _ | .arrayInitElem _ _, n, _ | .refI31, n, _
  | .i31Get _, n, _ | .const _, n, _ | .binOp _, n, _ | .unOp _, n, _ | .add128, n, _
  | .sub128, n, _ | .mulWide _, n, _ | .vecConst _, n, _ | .vecUnOp _, n, _
  | .vecBinOp _, n, _ | .vecTest _, n, _ | .vecShift _, n, _ | .vecBitmask _, n, _
  | .vecTernOp _, n, _ | .vecBitselect, n, _ | .vecLoad _ _ _, n, _ | .vecStore _ _, n, _
  | .vecLoadLane _ _ _ _, n, _ | .vecStoreLane _ _ _ _, n, _ | .vecLoadSplat _ _ _, n, _
  | .vecExtract _ _ _, n, _ | .vecReplace _ _, n, _ | .vecSplat _, n, _ | .vecShuffle _, n, _
  | .i32WrapI64, n, _ | .i64ExtendI32 _, n, _ | .f32DemoteF64, n, _ | .f64PromoteF32, n, _
  | .externConvertAny, n, _ | .anyConvertExtern, n, _ =>
      by
        have h1 := hint_one hs_s n
        cases hh : hintAt hs n <;> simp only [hh] at h1 <;>
          simp [attachInstr, detachInstr, hh, ← h1]
theorem join_list {hs : List (Nat × Hints Nat)} (hs_s : HintsSorted hs) : ∀ (l : List BInstr) (n : Nat),
    HintFree.list l = true →
    detachList (attachList hs l n).1 n = (l, (attachList hs l n).2, range hs n (attachList hs l n).2)
  | [], n, _ => by simp [attachList, detachList, range_self]
  | i :: is, n, hf => by
      simp only [HintFree.list, Bool.and_eq_true] at hf
      have ih₁ := join_instr hs_s i n hf.1
      have hc₁ := count_instr hs i n
      have ih₂ := join_list hs_s is (attachInstr hs i n).2 hf.2
      have hc₂ := count_list hs is (attachInstr hs i n).2
      simp only [attachList, detachList, ih₁, ih₂]
      rw [range_append hs_s (by omega) hc₂]
theorem join_catches {hs : List (Nat × Hints Nat)} (hs_s : HintsSorted hs) :
    ∀ (cs : List (Nat × List BInstr)) (n : Nat), HintFree.catches cs = true →
    detachCatches (attachCatches hs cs n).1 n =
      (cs, (attachCatches hs cs n).2, range hs n (attachCatches hs cs n).2)
  | [], n, _ => by simp [attachCatches, detachCatches, range_self]
  | (t, b) :: cs, n, hf => by
      simp only [HintFree.catches, Bool.and_eq_true] at hf
      have ih₁ := join_list hs_s b n hf.1
      have hc₁ := count_list hs b n
      have ih₂ := join_catches hs_s cs (attachList hs b n).2 hf.2
      have hc₂ := count_catches hs cs (attachList hs b n).2
      simp only [attachCatches, detachCatches, ih₁, ih₂]
      rw [range_append hs_s hc₁ hc₂]
theorem join_opt {hs : List (Nat × Hints Nat)} (hs_s : HintsSorted hs) :
    ∀ (o : Option (List BInstr)) (n : Nat), HintFree.opt o = true →
    detachOpt (attachOpt hs o n).1 n = (o, (attachOpt hs o n).2, range hs n (attachOpt hs o n).2)
  | none, n, _ => by simp [attachOpt, detachOpt, range_self]
  | some b, n, hf => by
      have ih := join_list hs_s b n (by simpa [HintFree.opt] using hf)
      simp only [attachOpt, detachOpt, ih]
end

theorem range_all {hs : List (Nat × Hints Nat)} {k : Nat} (h : ∀ p ∈ hs, p.1 < k) :
    range hs 0 k = hs := by
  simp only [range]
  rw [List.filter_eq_self]
  intro p hp; simp [h p hp]

/-- The hint join reads back: attaching sorted hints to a hint-free body and detaching
them again gives the body and the hints back. -/
theorem detach_attach {hs : List (Nat × Hints Nat)} (hs_s : HintsSorted hs) {b b' : List BInstr}
    (hb : HintFree.list b = true) (h : attachHints hs b = .ok b') : detachHints b' = (b, hs) := by
  unfold attachHints at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hlt _
      cases h
      have hj := join_list hs_s b 0 hb
      have hall : ∀ p ∈ hs, p.1 < (attachList hs b 0).2 := by
        intro p hp
        simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq] at hlt
        by_contra hc
        exact hlt ⟨p.1, ⟨p, hp, rfl⟩, by omega⟩
      unfold detachHints
      rw [hj, range_all hall]

mutual
theorem detach_hintFree_instr : ∀ (i : BInstr) (n : Nat), HintFree.instr (detachInstr i n).1 = true
  | .hinted _ j, n => by simp only [detachInstr]; exact detach_hintFree_instr j n
  | .block l t b, n => by simp [detachInstr, HintFree.instr, detach_hintFree_list b (n + 1)]
  | .loop l t b, n => by simp [detachInstr, HintFree.instr, detach_hintFree_list b (n + 1)]
  | .tryTable l t cs b, n => by simp [detachInstr, HintFree.instr, detach_hintFree_list b (n + 1)]
  | .if l t a e, n => by
      simp [detachInstr, HintFree.instr, detach_hintFree_list a (n + 1),
        detach_hintFree_list e (detachList a (n + 1)).2.1]
  | .try l t b cs ca, n => by
      simp [detachInstr, HintFree.instr, detach_hintFree_list b (n + 1),
        detach_hintFree_catches cs (detachList b (n + 1)).2.1,
        detach_hintFree_opt ca (detachCatches cs (detachList b (n + 1)).2.1).2.1]
  | .unreachable, n | .nop, n | .throw _, n | .throwRef, n | .contNew _, n
  | .contBind _ _, n | .suspend _, n | .resume _ _, n | .resumeThrow _ _ _, n
  | .resumeThrowRef _ _, n | .switch _ _, n | .br _, n | .brIf _, n
  | .brTable _ _, n | .brOnNull _, n | .brOnNonNull _, n | .brOnCast _ _ _, n
  | .brOnCastFail _ _ _, n | .brOnCastDescEq _ _ _, n | .brOnCastDescEqFail _ _ _, n
  | .return, n | .call _, n | .callRef _, n | .callIndirect _ _, n
  | .returnCall _, n | .returnCallRef _, n | .returnCallIndirect _ _, n | .drop, n
  | .select _, n | .localGet _, n | .localSet _, n | .localTee _, n
  | .globalGet _, n | .globalSet _, n | .load _ _ _, n | .loadS _ _ _ _ _, n
  | .store _ _ _, n | .storeS _ _ _ _, n | .atomic _ _ _, n | .atomicFence, n
  | .memorySize _, n | .memoryGrow _, n | .memoryFill _, n | .memoryCopy _ _, n
  | .memoryInit _ _, n | .dataDrop _, n | .tableGet _, n | .tableSet _, n
  | .tableSize _, n | .tableGrow _, n | .tableFill _, n | .tableCopy _ _, n
  | .tableInit _ _, n | .elemDrop _, n | .refNull _, n | .refFunc _, n
  | .refIsNull, n | .refAsNonNull, n | .refEq, n | .refTest _, n | .refCast _, n
  | .refCastDescEq _, n | .refGetDesc _, n | .structNew _, n
  | .structNewDefault _, n | .structNewDesc _, n | .structNewDefaultDesc _, n
  | .structGet _ _ _, n | .structSet _ _, n | .arrayNew _, n | .arrayNewDefault _, n
  | .arrayNewFixed _ _, n | .arrayNewData _ _, n | .arrayNewElem _ _, n
  | .arrayGet _ _, n | .arraySet _, n | .arrayLen, n | .arrayFill _, n
  | .arrayCopy _ _, n | .arrayInitData _ _, n | .arrayInitElem _ _, n | .refI31, n
  | .i31Get _, n | .const _, n | .binOp _, n | .unOp _, n | .add128, n
  | .sub128, n | .mulWide _, n | .vecConst _, n | .vecUnOp _, n
  | .vecBinOp _, n | .vecTest _, n | .vecShift _, n | .vecBitmask _, n
  | .vecTernOp _, n | .vecBitselect, n | .vecLoad _ _ _, n | .vecStore _ _, n
  | .vecLoadLane _ _ _ _, n | .vecStoreLane _ _ _ _, n | .vecLoadSplat _ _ _, n
  | .vecExtract _ _ _, n | .vecReplace _ _, n | .vecSplat _, n | .vecShuffle _, n
  | .i32WrapI64, n | .i64ExtendI32 _, n | .f32DemoteF64, n | .f64PromoteF32, n
  | .externConvertAny, n | .anyConvertExtern, n => by simp [detachInstr, HintFree.instr]
theorem detach_hintFree_list : ∀ (l : List BInstr) (n : Nat), HintFree.list (detachList l n).1 = true
  | [], n => by simp [detachList, HintFree.list]
  | i :: is, n => by
      simp [detachList, HintFree.list, detach_hintFree_instr i n,
        detach_hintFree_list is (detachInstr i n).2.1]
theorem detach_hintFree_catches : ∀ (cs : List (Nat × List BInstr)) (n : Nat),
    HintFree.catches (detachCatches cs n).1 = true
  | [], n => by simp [detachCatches, HintFree.catches]
  | (t, b) :: cs, n => by
      simp [detachCatches, HintFree.catches, detach_hintFree_list b n,
        detach_hintFree_catches cs (detachList b n).2.1]
theorem detach_hintFree_opt : ∀ (o : Option (List BInstr)) (n : Nat),
    HintFree.opt (detachOpt o n).1 = true
  | none, n => by simp [detachOpt, HintFree.opt]
  | some b, n => by simp [detachOpt, HintFree.opt, detach_hintFree_list b n]
end

/-- The body `detachHints` returns is hint-free. -/
theorem detachHints_hintFree (b : List BInstr) : HintFree.list (detachHints b).1 = true := by
  simp only [detachHints]; exact detach_hintFree_list b 0

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
