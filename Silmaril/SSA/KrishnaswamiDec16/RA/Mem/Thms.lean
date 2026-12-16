module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Mem.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Mem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Mem.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace FMap

section Cell

variable {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] [Infinite 𝔸] [NomCell 𝔸 β]
  {m₁ m₂ m : FMap 𝔸 β} {a : 𝔸}

/-- A cell at a name that the frame does not have can be put in or replaced. -/
theorem join_insert_of_not_mem (h : Join m₁ m₂ m) (ha : a ∉ m₂.dom) (b : β) :
    Join (m₁.insert a b) m₂ (m.insert a b) :=
  proof_join_insert_of_not_mem h ha b

/-- A name that the frame does not have can be taken away. -/
theorem join_erase_of_not_mem (h : Join m₁ m₂ m) (ha : a ∉ m₂.dom) :
    Join (m₁.erase a) m₂ (m.erase a) :=
  proof_join_erase_of_not_mem h ha

end Cell

section Union

variable {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸]

theorem val_union (m₁ m₂ : FMap 𝔸 β) (a : 𝔸) : (union m₁ m₂).val a = (m₁.val a).or (m₂.val a) :=
  proof_val_union m₁ m₂ a

theorem val_restrict (m : FMap 𝔸 β) (s : Finset 𝔸) (a : 𝔸) :
    (m.restrict s).val a = if a ∈ s then m.val a else none :=
  proof_val_restrict m s a

@[simp] theorem dom_restrict (m : FMap 𝔸 β) (s : Finset 𝔸) : (m.restrict s).dom = m.dom ∩ s :=
  proof_dom_restrict m s

theorem val_restrict_of_mem (m : FMap 𝔸 β) {s : Finset 𝔸} {a : 𝔸} (ha : a ∈ s) :
    (m.restrict s).val a = m.val a :=
  ite_eq_left ha

theorem val_restrict_of_not_mem (m : FMap 𝔸 β) {s : Finset 𝔸} {a : 𝔸} (ha : a ∉ s) :
    (m.restrict s).val a = none :=
  ite_eq_right ha

end Union

section Names

variable {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 β]

/-- The names of a map with a cell put in are names of the map or of the cell, or the name of
the cell. -/
theorem supp_insert_subset (m : FMap 𝔸 β) (a : 𝔸) (b : β) :
    supp (𝔸 := 𝔸) (m.insert a b) ⊆ Insert.insert a (supp m ∪ supp b) :=
  proof_supp_insert_subset m a b

/-- The names of a map are names of the map with a cell put at a new name. -/
theorem supp_subset_insert {m : FMap 𝔸 β} {a : 𝔸} (ha : a ∉ m.dom) (b : β) :
    supp (𝔸 := 𝔸) m ⊆ supp (m.insert a b) :=
  proof_supp_subset_insert ha b

/-- The names of a map with a name taken away are names of the map. -/
theorem supp_erase_subset (m : FMap 𝔸 β) (a : 𝔸) : supp (𝔸 := 𝔸) (m.erase a) ⊆ supp m :=
  proof_supp_erase_subset m a

end Names

section Excl

variable {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 β]
  {m₁ m₂ m : FMap 𝔸 (Excl β)} {a : 𝔸}

/-- Maps of cells that cannot be shared join exactly if their domains are disjoint, and the join
is the union. -/
theorem excl_join_iff : Join m₁ m₂ m ↔ Disjoint m₁.dom m₂.dom ∧ m = union m₁ m₂ :=
  proof_excl_join_iff

/-- Two maps of cells that cannot be shared, with disjoint domains, have a join. -/
theorem excl_join_union (hd : Disjoint m₁.dom m₂.dom) : Join m₁ m₂ (union m₁ m₂) :=
  proof_excl_join_union hd

/-- A name of the first map is not a name of the second. -/
theorem excl_not_mem_right (h : Join m₁ m₂ m) (ha : a ∈ m₁.dom) : a ∉ m₂.dom :=
  proof_excl_not_mem_right h ha

/-- The join has the cells of the first map. -/
theorem excl_join_val_left (h : Join m₁ m₂ m) {b : Excl β} (e : m₁.val a = some b) :
    m.val a = some b :=
  (join_val_right_none h (val_eq_none (excl_not_mem_right h (mem_dom_of_eq_some e)))).trans e

/-- The join has the cells of the second map. -/
theorem excl_join_val_right (h : Join m₁ m₂ m) {b : Excl β} (e : m₂.val a = some b) :
    m.val a = some b :=
  excl_join_val_left (join_comm h) e

/-- A cell of the join is a cell of one of the two maps. -/
theorem excl_join_val (h : Join m₁ m₂ m) {b : Excl β} (e : m.val a = some b) :
    m₁.val a = some b ∨ m₂.val a = some b := by
  cases e₁ : m₁.val a with
  | none => exact Or.inr ((join_val_left_none h e₁).symm.trans e)
  | some x => exact Or.inl (congrArg some (Option.some.inj ((excl_join_val_left h e₁).symm.trans e)))

/-- (W2) for maps of cells that cannot be shared: a part that is moved off the names of a map,
to names that are new to both, still joins with the map. -/
theorem excl_w2 : NomSepAlg.W2 𝔸 (FMap 𝔸 (Excl β)) :=
  proof_excl_w2

/-- A map of cells that cannot be shared is the join of its restrictions to two disjoint sets
that cover its domain. -/
theorem excl_join_restrict {s₁ s₂ : Finset 𝔸} (hd : Disjoint s₁ s₂) (hm : m.dom = s₁ ∪ s₂) :
    Join (m.restrict s₁) (m.restrict s₂) m :=
  proof_excl_join_restrict hd hm

/-- A part of a map of cells that cannot be shared is its restriction to the domain of the
part. -/
theorem excl_eq_restrict (h : Join m₁ m₂ m) : m₁ = m.restrict m₁.dom :=
  proof_excl_eq_restrict h

end Excl

end FMap

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- (W1) for memories. -/
theorem mem_w1 : NomSepAlg.W1 𝔸 (Mem 𝔸) := FMap.w1

/-- (W2) for memories. -/
theorem mem_w2 : NomSepAlg.W2 𝔸 (Mem 𝔸) := FMap.excl_w2

/-- The names of a history of a memory are names of the memory. -/
theorem supp_hist_subset {m : Mem 𝔸} {l : 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩) :
    supp (𝔸 := 𝔸) h ⊆ supp m := by
  rw [← Excl.supp_mk]
  exact FMap.supp_val_subset e

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem erase_val (m : Mem 𝔸) (a : 𝔸) : (erase m).val a = (m.val a).map fun c => c.val.lastVal :=
  proof_erase_val m a

omit [DecidableEq 𝔸] [Infinite 𝔸] in
@[simp] theorem erase_dom (m : Mem 𝔸) : (erase m).dom = m.dom :=
  proof_erase_dom m

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem erase_val_some {m : Mem 𝔸} {l : 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩) :
    (erase m).val l = some h.lastVal := by
  rw [erase_val, e]
  rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The erasure is equivariant. -/
theorem erase_smul (π : FinPerm 𝔸) (m : Mem 𝔸) : erase (π • m) = π • erase m :=
  proof_erase_smul π m

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem erase_empty : erase (FMap.empty : Mem 𝔸) = Heap.empty := rfl

theorem erase_emp : erase (emp : Mem 𝔸) = emp := rfl

omit [Infinite 𝔸] in
theorem erase_union (m₁ m₂ : Mem 𝔸) : erase (FMap.union m₁ m₂) = Heap.union (erase m₁) (erase m₂) := by
  refine Heap.ext_val (funext fun a => ?_)
  rw [Heap.union_val, erase_val, erase_val, erase_val, FMap.val_union]
  cases m₁.val a <;> rfl

/-- The erasure of a join is the join of the erasures. -/
theorem erase_join {m₁ m₂ m : Mem 𝔸} (h : Join m₁ m₂ m) :
    Join (erase m₁) (erase m₂) (erase m) := by
  obtain ⟨hd, rfl⟩ := FMap.excl_join_iff.1 h
  exact Heap.join_iff.2 ⟨hd, erase_union m₁ m₂⟩

/-- Two memories join if their erasures do. -/
theorem join_of_erase_join {m₁ m₂ : Mem 𝔸} {h : Heap 𝔸} (hj : Join (erase m₁) (erase m₂) h) :
    ∃ m, Join m₁ m₂ m ∧ erase m = h := by
  obtain ⟨hd, rfl⟩ := Heap.join_iff.1 hj
  exact ⟨FMap.union m₁ m₂, FMap.excl_join_union hd, erase_union m₁ m₂⟩

omit [Infinite 𝔸] in
theorem erase_restrict (m : Mem 𝔸) {h₁ h₂ : Heap 𝔸} (e : erase m = Heap.union h₁ h₂) : erase (m.restrict h₁.dom) = h₁ :=
  proof_erase_restrict m e

/-- A memory whose erasure is a product of two heaps is a product of two memories over them. -/
theorem erase_split {m : Mem 𝔸} {h₁ h₂ : Heap 𝔸} (hj : Join h₁ h₂ (erase m)) :
    ∃ m₁ m₂, Join m₁ m₂ m ∧ erase m₁ = h₁ ∧ erase m₂ = h₂ :=
  proof_erase_split hj

/-- The two memories are unique. -/
theorem erase_split_unique {m m₁ m₂ m₁' m₂' : Mem 𝔸} (hj : Join m₁ m₂ m) (hj' : Join m₁' m₂' m)
    (e₁ : erase m₁ = erase m₁') : m₁ = m₁' := by
  rw [FMap.excl_eq_restrict hj, FMap.excl_eq_restrict hj', ← erase_dom m₁, e₁, erase_dom]

/-- The erasure has no name that the memory has not. -/
theorem supp_erase_subset (m : Mem 𝔸) : supp (𝔸 := 𝔸) (erase m) ⊆ supp m :=
  supp_map_subset erase erase_smul m

omit [Infinite 𝔸] in
/-- The erasure of a memory with a history put at `l`. -/
theorem erase_insert (m : Mem 𝔸) (l : 𝔸) (h : Hist 𝔸) :
    erase (m.insert l ⟨h⟩) = (erase m).set l h.lastVal :=
  proof_erase_insert m l h

omit [Infinite 𝔸] in
/-- The erasure of a memory without the location `l`. -/
theorem erase_remove (m : Mem 𝔸) (l : 𝔸) : erase (FMap.erase m l) = (erase m).erase l :=
  proof_erase_remove m l

omit [Infinite 𝔸] in
theorem ofHeap_val (h : Heap 𝔸) (a : 𝔸) : (ofHeap h).val a = (h.val a).map fun v =>
    (⟨Hist.one 1 Nat.one_pos (v, (RA.View.zero : RA.View 𝔸).set a 1)⟩ : Excl (Hist 𝔸)) :=
  proof_ofHeap_val h a

omit [Infinite 𝔸] in
@[simp] theorem ofHeap_dom (h : Heap 𝔸) : (ofHeap h).dom = h.dom :=
  proof_ofHeap_dom h

omit [Infinite 𝔸] in
/-- Every heap is the erasure of its memory. -/
theorem erase_ofHeap (h : Heap 𝔸) : erase (ofHeap h) = h :=
  proof_erase_ofHeap h

omit [Infinite 𝔸] in
theorem ofHeap_smul (π : FinPerm 𝔸) (h : Heap 𝔸) : ofHeap (π • h) = π • ofHeap h :=
  proof_ofHeap_smul π h

/-- The memory of a heap has the names of the heap. -/
theorem supp_ofHeap (h : Heap 𝔸) : supp (𝔸 := 𝔸) (ofHeap h) = supp h := by
  refine Finset.Subset.antisymm (supp_map_subset ofHeap ofHeap_smul h) ?_
  have := supp_erase_subset (ofHeap h)
  rwa [erase_ofHeap] at this

end RAV

end SSA
