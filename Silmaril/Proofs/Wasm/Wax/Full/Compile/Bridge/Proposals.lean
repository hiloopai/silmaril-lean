module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Domain.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Proposals.Defs

public section

/-! # Bridge: the representable domain uses no post-3.0 proposal -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Proposals

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Bridge Silmaril.Wasm.Wax.Full.Target

theorem heap {h : HeapType Nat} (hh : heapOk h = true) : h.proposals = [] := by
  cases h <;> simp_all [heapOk, HeapType.proposals]

theorem ref {r : RefType Nat} (hr : refOk r = true) : r.proposals = [] := heap hr

theorem val {v : BValType} (hv : valOk v = true) : v.proposals = [] := by
  cases v with
  | ref r => exact ref hv
  | «alias» a => exact nomatch a
  | _ => rfl

theorem storage {s : BStorageType} (hs : storageOk s = true) : s.proposals = [] := by
  cases s with
  | value v => exact val hs
  | packed _ => rfl

theorem comp {c : BCompType} (hc : compOk c = true) : c.proposals = [] := by
  cases c with
  | func f =>
    simp only [compOk, Bool.and_eq_true, List.all_eq_true] at hc
    simp only [CompType.proposals, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
    exact ⟨fun p hp => val (by have := hc.1 p hp; simp_all),
      fun v hv => val (hc.2 v hv)⟩
  | struct fs =>
    simp only [compOk, List.all_eq_true, Bool.and_eq_true] at hc
    simp only [CompType.proposals, List.flatMap_eq_nil_iff]
    exact fun p hp => storage (hc p hp).2
  | array f => exact storage hc
  | cont _ => simp [compOk] at hc

theorem sub {s : BSubType} (hs : subOk s = true) : s.proposals = [] := by
  simp only [subOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hs
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hs
  simp [SubType.proposals, comp h3, h1, h2]

theorem limits {l : Limits} (hl : limitsOk l = true) : l.proposals = [] := by
  simp only [limitsOk, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hl
  simp [Limits.proposals, hl.1.1.1, hl.1.1.2]

theorem blockType {b : Option (Target.BlockType Spelling.binary)} (hb : blockTypeOk b = true) :
    BlockType.proposals b = [] := by
  rcases b with _ | (_ | v)
  · rfl
  · rfl
  · exact val hb

theorem own {i : BInstr} (hi : inCore i = true) : i.ownProposals = [] := by
  cases i <;> simp_all [inCore, Instr.ownProposals, blockType, ref, heap]
  rename_i ts
  cases ts <;> simp_all [List.flatMap_eq_nil_iff, List.all_eq_true, val]

theorem preorderList_append {R : Spelling} (a b : List (Instr R)) :
    preorderList (a ++ b) = preorderList a ++ preorderList b := by
  induction a with
  | nil => simp [preorderList]
  | cons i is ih => simp [preorderList, ih]

/-- Every instruction in the pre-order walk of a representable body is representable. -/
theorem preorder_lt : ∀ (n : Nat) (i : BInstr), sizeOf i < n → inCore i = true →
    ∀ j ∈ i.preorder, inCore j = true
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, hn, hi => by
    have ihl : ∀ l : List BInstr, sizeOf l < sizeOf i → inCoreList l = true →
        ∀ j ∈ preorderList l, inCore j = true := by
      intro l hl
      induction l with
      | nil => simp [preorderList]
      | cons k ks ihk =>
        intro hk j hj
        simp only [inCoreList, Bool.and_eq_true] at hk
        simp only [preorderList, List.mem_append] at hj
        have hsk : sizeOf k < sizeOf i := by simp at hl; omega
        rcases hj with hj | hj
        · exact preorder_lt n k (by omega) hk.1 j hj
        · exact ihk (by simp at hl ⊢; omega) hk.2 j hj
    cases i
    case block l bt b =>
      simp only [inCore, Bool.and_eq_true] at hi
      simp only [Instr.preorder, List.mem_cons]
      rintro j (rfl | hj)
      · simp [inCore, hi.1, hi.2]
      · exact ihl b (by simp; omega) hi.2 j hj
    case loop l bt b =>
      simp only [inCore, Bool.and_eq_true] at hi
      simp only [Instr.preorder, List.mem_cons]
      rintro j (rfl | hj)
      · simp [inCore, hi.1, hi.2]
      · exact ihl b (by simp; omega) hi.2 j hj
    case «if» l bt c e =>
      simp only [inCore, Bool.and_eq_true] at hi
      simp only [Instr.preorder, List.mem_cons, List.mem_append]
      rintro j (rfl | hj | hj)
      · simp [inCore, hi.1.1, hi.1.2, hi.2]
      · exact ihl c (by simp; omega) hi.1.2 j hj
      · exact ihl e (by simp; omega) hi.2 j hj
    case tryTable l bt cs b =>
      simp only [inCore, Bool.and_eq_true] at hi
      simp only [Instr.preorder, List.mem_cons]
      rintro j (rfl | hj)
      · simp [inCore, hi.1.1, hi.1.2, hi.2]
      · exact ihl b (by simp; omega) hi.2 j hj
    case «try» => simp [inCore] at hi
    case hinted => simp [inCore] at hi
    all_goals
      simp only [Instr.preorder, List.mem_singleton]
      rintro j rfl
      exact hi

theorem preorderList_inCore : ∀ (l : List BInstr), inCoreList l = true →
    ∀ j ∈ preorderList l, inCore j = true
  | [] => by simp [preorderList]
  | k :: ks => by
    intro hk j hj
    simp only [inCoreList, Bool.and_eq_true] at hk
    simp only [preorderList, List.mem_append] at hj
    rcases hj with hj | hj
    · exact preorder_lt _ k (Nat.lt_succ_self _) hk.1 j hj
    · exact preorderList_inCore ks hk.2 j hj

theorem expr {b : List BInstr} (hb : inCoreList b = true) : exprProposals b = [] := by
  simp only [exprProposals, List.flatMap_eq_nil_iff]
  exact fun j hj => own (preorderList_inCore b hb j hj)

theorem module {t : Target.Module} (ht : inCoreModule t = true) : t.proposals = [] := by
  simp only [inCoreModule, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, him⟩, -⟩, -⟩, hco⟩, htb⟩, hme⟩, -⟩, hgl⟩, -⟩, -⟩, hel⟩, hda⟩ := ht
  have hused :
      (t.types.flatMap (fun g => g.toList.flatMap (·.2.proposals)) ++
        t.imports.flatMap (·.desc.proposals) ++
        t.tables.flatMap (fun t => t.type.reftype.proposals ++ (t.init.map exprProposals).getD []) ++
        t.memories.flatMap Limits.proposals ++
        t.globals.flatMap (fun g => g.type.typ.proposals ++ exprProposals g.init) ++
        t.elem.flatMap (fun e => e.type.proposals ++ e.init.flatMap exprProposals ++
          exprProposals e.mode.exprs) ++
        t.code.flatMap (fun c => c.locals.flatMap (·.proposals) ++ exprProposals c.body) ++
        t.data.flatMap (fun d => exprProposals d.mode.exprs)) = [] := by
    simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro g hg p hp
      have := hty g hg
      simp only [recOk, List.all_eq_true, Bool.and_eq_true] at this
      exact sub (this p hp).2
    · intro i hi
      have := him i hi
      cases hd : i.desc <;> simp_all [externOk, ImportDesc.proposals, tableTypeOk, globalTypeOk,
        ref, val, limits, Bool.and_eq_true]
    · intro tb htbm
      have := htb tb htbm
      simp only [tableOk, tableTypeOk, Bool.and_eq_true] at this
      refine ⟨ref this.1.2, ?_⟩
      rcases hi : tb.init with _ | e
      · rfl
      · have := this.2; rw [hi] at this; exact expr (by simpa using this)
    · exact fun l hl => limits (hme l hl)
    · intro g hg
      have := hgl g hg
      simp only [globalOk, globalTypeOk, Bool.and_eq_true] at this
      exact ⟨val this.1, expr this.2⟩
    · intro e he
      have := hel e he
      simp only [elemOk, exprsOk, Bool.and_eq_true, List.all_eq_true] at this
      refine ⟨⟨ref this.1.1, fun b hb => expr (this.1.2 b hb)⟩, ?_⟩
      have h2 := this.2
      cases hm : e.mode with
      | active x off =>
        rw [hm] at h2
        simp only [Bool.and_eq_true] at h2
        exact expr h2.2
      | _ => simp [SegmentMode.exprs, exprProposals, preorderList]
    · intro c hc
      have := hco c hc
      simp only [codeOk, Bool.and_eq_true, List.all_eq_true] at this
      exact ⟨fun v hv => val (this.1 v hv), expr this.2⟩
    · intro d hd
      have := hda d hd
      cases hm : d.mode with
      | active x off =>
        simp only [dataOk, hm, Bool.and_eq_true] at this
        exact expr this.2
      | _ => simp [SegmentMode.exprs, exprProposals, preorderList]
  simp only [Module.proposals, hused]
  simp

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Proposals
