module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Mem.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Mem.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

namespace FMap

section Cell

variable {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] [Infinite 𝔸] [NomCell 𝔸 β]
  {m₁ m₂ m : FMap 𝔸 β} {a : 𝔸}

theorem proof_join_insert_of_not_mem (h : Join m₁ m₂ m) (ha : a ∉ m₂.dom) (b : β) :
    Join (m₁.insert a b) m₂ (m.insert a b) :=
  join_iff.2 fun x => by
    by_cases hx : x = a
    · subst hx
      rw [val_insert_self, val_insert_self, val_eq_none ha]
      exact OJoin.none_right _
    · rw [val_insert_of_ne _ hx, val_insert_of_ne _ hx]
      exact join_iff.1 h x

theorem proof_join_erase_of_not_mem (h : Join m₁ m₂ m) (ha : a ∉ m₂.dom) :
    Join (m₁.erase a) m₂ (m.erase a) :=
  join_iff.2 fun x => by
    by_cases hx : x = a
    · subst hx
      rw [val_erase_self, val_erase_self, val_eq_none ha]
      exact OJoin.none_left _
    · rw [val_erase_of_ne _ hx, val_erase_of_ne _ hx]
      exact join_iff.1 h x

end Cell

section Union

variable {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸]

theorem proof_val_union (m₁ m₂ : FMap 𝔸 β) (a : 𝔸) : (union m₁ m₂).val a = (m₁.val a).or (m₂.val a) :=
  rfl

theorem proof_val_restrict (m : FMap 𝔸 β) (s : Finset 𝔸) (a : 𝔸) :
    (m.restrict s).val a = if a ∈ s then m.val a else none :=
  rfl

@[local simp] theorem proof_dom_restrict (m : FMap 𝔸 β) (s : Finset 𝔸) : (m.restrict s).dom = m.dom ∩ s := rfl

end Union

section Names

variable {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 β]

theorem proof_supp_insert_subset (m : FMap 𝔸 β) (a : 𝔸) (b : β) :
    supp (𝔸 := 𝔸) (m.insert a b) ⊆ Insert.insert a (supp m ∪ supp b) := fun x hx => by
  rw [mem_supp] at hx
  rw [Finset.mem_insert, Finset.mem_union]
  rcases hx with hx | ⟨a', b', e, hx⟩
  · rw [dom_insert, Finset.mem_insert] at hx
    exact hx.imp id fun h => Or.inl (dom_subset_supp m h)
  · by_cases ha : a' = a
    · subst ha
      rw [val_insert_self] at e
      obtain rfl := Option.some.inj e
      exact Or.inr (Or.inr hx)
    · rw [val_insert_of_ne _ ha] at e
      exact Or.inr (Or.inl (supp_val_subset e hx))

theorem proof_supp_subset_insert {m : FMap 𝔸 β} {a : 𝔸} (ha : a ∉ m.dom) (b : β) :
    supp (𝔸 := 𝔸) m ⊆ supp (m.insert a b) := fun x hx => by
  rw [mem_supp] at hx ⊢
  rcases hx with hx | ⟨a', b', e, hx⟩
  · exact Or.inl (Finset.mem_insert_of_mem hx)
  · refine Or.inr ⟨a', b', ?_, hx⟩
    rw [val_insert_of_ne _ fun h => ha (by rw [← h]; exact mem_dom_of_eq_some e)]
    exact e

theorem proof_supp_erase_subset (m : FMap 𝔸 β) (a : 𝔸) : supp (𝔸 := 𝔸) (m.erase a) ⊆ supp m :=
  fun x hx => by
    rw [mem_supp] at hx ⊢
    rcases hx with hx | ⟨a', b', e, hx⟩
    · exact Or.inl (Finset.mem_of_mem_erase hx)
    · refine Or.inr ⟨a', b', ?_, hx⟩
      by_cases ha : a' = a
      · subst ha
        rw [val_erase_self] at e
        cases e
      · rwa [val_erase_of_ne _ ha] at e

end Names

section Excl

variable {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 β]
  {m₁ m₂ m : FMap 𝔸 (Excl β)} {a : 𝔸}

theorem proof_excl_join_iff : Join m₁ m₂ m ↔ Disjoint m₁.dom m₂.dom ∧ m = union m₁ m₂ := by
  constructor
  · intro h
    refine ⟨join_excl_disjoint h, ext_val (funext fun a => ?_)⟩
    show m.val a = (m₁.val a).or (m₂.val a)
    cases e₁ : m₁.val a with
    | none =>
      rw [join_val_left_none h e₁]
      rfl
    | some x =>
      cases e₂ : m₂.val a with
      | none =>
        rw [join_val_right_none h e₂, e₁]
        rfl
      | some y =>
        obtain ⟨z, hz, -⟩ := join_val_some h e₁ e₂
        exact (Excl.not_cjoin hz).elim
  · rintro ⟨hd, rfl⟩
    refine join_iff.2 fun a => ?_
    show OJoin (m₁.val a) (m₂.val a) ((m₁.val a).or (m₂.val a))
    cases e₁ : m₁.val a with
    | none => exact OJoin.none_left _
    | some x =>
      cases e₂ : m₂.val a with
      | none => exact OJoin.none_right _
      | some y =>
        exact (Finset.disjoint_left.1 hd (mem_dom_of_eq_some e₁) (mem_dom_of_eq_some e₂)).elim

theorem proof_excl_join_union (hd : Disjoint m₁.dom m₂.dom) : Join m₁ m₂ (union m₁ m₂) :=
  proof_excl_join_iff.2 ⟨hd, rfl⟩

theorem proof_excl_not_mem_right (h : Join m₁ m₂ m) (ha : a ∈ m₁.dom) : a ∉ m₂.dom :=
  Finset.disjoint_left.1 (join_excl_disjoint h) ha

theorem proof_excl_w2 : NomSepAlg.W2 𝔸 (FMap 𝔸 (Excl β)) := by
  rintro p w π C C' ⟨wp, hj⟩ hC' h1 _ h3
  refine ⟨union w (π • p), proof_excl_join_union ?_⟩
  have hd := join_excl_disjoint hj
  rw [Finset.disjoint_left] at hd ⊢
  intro b hbw hbp
  rw [smul_dom, FinPerm.mem_map] at hbp
  have hbC' : b ∉ C' := fun hb => Finset.disjoint_left.1 hC' hb
    (Finset.mem_union_right _ (dom_subset_supp w hbw))
  have haC' : π⁻¹ b ∉ C' := fun ha => Finset.disjoint_left.1 hC' ha
    (Finset.mem_union_left _ (dom_subset_supp p hbp))
  by_cases haC : π⁻¹ b ∈ C
  · have := h1 _ haC
    rw [FinPerm.apply_inv_self] at this
    exact hbC' this
  · have e := h3 _ haC haC'
    rw [FinPerm.apply_inv_self] at e
    rw [← e] at hbp
    exact hd hbw hbp

theorem proof_excl_join_restrict {s₁ s₂ : Finset 𝔸} (hd : Disjoint s₁ s₂) (hm : m.dom = s₁ ∪ s₂) :
    Join (m.restrict s₁) (m.restrict s₂) m := by
  refine proof_excl_join_iff.2 ⟨?_, ext_val (funext fun a => ?_)⟩
  · rw [proof_dom_restrict, proof_dom_restrict]
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hd)
  · rw [proof_val_union, proof_val_restrict, proof_val_restrict]
    by_cases h1 : a ∈ s₁
    · rw [RA.ifp h1, RA.ifn (Finset.disjoint_left.1 hd h1)]
      cases m.val a <;> rfl
    · rw [RA.ifn h1]
      by_cases h2 : a ∈ s₂
      · rw [RA.ifp h2]
        rfl
      · rw [RA.ifn h2]
        exact val_eq_none fun h => by
          rw [hm, Finset.mem_union] at h
          exact h.elim h1 h2

theorem proof_excl_eq_restrict (h : Join m₁ m₂ m) : m₁ = m.restrict m₁.dom := by
  refine ext_val (funext fun a => ?_)
  rw [proof_val_restrict]
  by_cases ha : a ∈ m₁.dom
  · rw [RA.ifp ha]
    exact (join_val_right_none h (val_eq_none (proof_excl_not_mem_right h ha))).symm
  · rw [RA.ifn ha]
    exact val_eq_none ha

end Excl

end FMap

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_erase_val (m : Mem 𝔸) (a : 𝔸) : (erase m).val a = (m.val a).map fun c => c.val.lastVal :=
  rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
@[local simp] theorem proof_erase_dom (m : Mem 𝔸) : (erase m).dom = m.dom := rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_erase_smul (π : FinPerm 𝔸) (m : Mem 𝔸) : erase (π • m) = π • erase m := by
  refine Heap.ext_val (funext fun a => ?_)
  rw [Heap.smul_val, proof_erase_val, proof_erase_val, FMap.smul_val]
  cases m.val (π⁻¹ a) with
  | none => rfl
  | some c => exact congrArg some (Hist.lastVal_smul π c.val)

omit [Infinite 𝔸] in
theorem proof_erase_restrict (m : Mem 𝔸) {h₁ h₂ : Heap 𝔸} (e : erase m = Heap.union h₁ h₂) : erase (m.restrict h₁.dom) = h₁ := by
  refine Heap.ext_val (funext fun a => ?_)
  rw [proof_erase_val, FMap.proof_val_restrict]
  by_cases ha : a ∈ h₁.dom
  · rw [RA.ifp ha, ← proof_erase_val, e, Heap.union_val]
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((h₁.hdom a).1 ha)
    rw [hv]
    rfl
  · rw [RA.ifn ha, Heap.val_eq_none ha]
    rfl

theorem proof_erase_split {m : Mem 𝔸} {h₁ h₂ : Heap 𝔸} (hj : Join h₁ h₂ (erase m)) :
    ∃ m₁ m₂, Join m₁ m₂ m ∧ erase m₁ = h₁ ∧ erase m₂ = h₂ := by
  obtain ⟨hd, e⟩ := Heap.join_iff.1 hj
  refine ⟨m.restrict h₁.dom, m.restrict h₂.dom, FMap.proof_excl_join_restrict hd ?_,
    proof_erase_restrict m e, proof_erase_restrict m (e.trans (Heap.union_comm hd))⟩
  rw [← proof_erase_dom, e, Heap.union_dom]

omit [Infinite 𝔸] in
theorem proof_erase_insert (m : Mem 𝔸) (l : 𝔸) (h : Hist 𝔸) :
    erase (m.insert l ⟨h⟩) = (erase m).set l h.lastVal := by
  refine Heap.ext_val (funext fun a => ?_)
  rw [Heap.set_val, proof_erase_val, FMap.val_insert]
  by_cases e : a = l
  · rw [RA.ifp e, RA.ifp e]
    rfl
  · rw [RA.ifn e, RA.ifn e]
    rfl

omit [Infinite 𝔸] in
theorem proof_erase_remove (m : Mem 𝔸) (l : 𝔸) : erase (FMap.erase m l) = (erase m).erase l := by
  refine Heap.ext_val (funext fun a => ?_)
  rw [Heap.erase_val, proof_erase_val, FMap.val_erase]
  by_cases e : a = l
  · rw [RA.ifp e, RA.ifp e]
    rfl
  · rw [RA.ifn e, RA.ifn e]
    rfl

omit [Infinite 𝔸] in
theorem proof_ofHeap_val (h : Heap 𝔸) (a : 𝔸) : (ofHeap h).val a = (h.val a).map fun v =>
    (⟨Hist.one 1 Nat.one_pos (v, (RA.View.zero : RA.View 𝔸).set a 1)⟩ : Excl (Hist 𝔸)) :=
  rfl

omit [Infinite 𝔸] in
@[local simp] theorem proof_ofHeap_dom (h : Heap 𝔸) : (ofHeap h).dom = h.dom := rfl

omit [Infinite 𝔸] in
theorem proof_erase_ofHeap (h : Heap 𝔸) : erase (ofHeap h) = h := by
  refine Heap.ext_val (funext fun a => ?_)
  rw [proof_erase_val, proof_ofHeap_val]
  cases h.val a with
  | none => rfl
  | some v => exact congrArg some (Hist.lastVal_one 1 Nat.one_pos v _)

omit [Infinite 𝔸] in
theorem proof_ofHeap_smul (π : FinPerm 𝔸) (h : Heap 𝔸) : ofHeap (π • h) = π • ofHeap h := by
  refine FMap.ext_val (funext fun a => ?_)
  rw [FMap.smul_val, proof_ofHeap_val, proof_ofHeap_val, Heap.smul_val]
  cases h.val (π⁻¹ a) with
  | none => rfl
  | some v =>
    show some _ = some _
    refine congrArg some (congrArg Excl.mk ?_)
    rw [Hist.smul_one]
    show _ = Hist.one 1 Nat.one_pos (π • v, π • (RA.View.zero : RA.View 𝔸).set (π⁻¹ a) 1)
    rw [RA.View.smul_set, RA.View.smul_zero, FinPerm.apply_inv_self]

end RAV

end SSA
