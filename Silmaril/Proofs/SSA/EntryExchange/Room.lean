module

public import Silmaril.Proofs.SSA.EntryExchange.Cells

/-! Two finite passes. Count addresses and distinct names, not occurrences. -/

public section
namespace SSA.EntryExchange.Proofs

open Ref SSA.Std Nom

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B : sig.Ty}
  {P : Assn (model N) (A :: Γ)}

private theorem available_after (γ : (model N).env Γ) (w : Heap N) (K : Finset N) (k : N) (b : Val N) :
    (usable γ w (insert k K)).card ≤ (usable γ (w.set k b) K).card + 1 := by
  have sub : usable γ w (insert k K) ⊆ insert k (usable γ (w.set k b) K) := by
    intro t ht
    by_cases h : t = k
    · subst t; exact Finset.mem_insert_self _ _
    obtain ⟨a, f⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp a).resolve_left h, ?_⟩)
    rwa [Heap.set_val, ite_eq_right h]
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

private theorem skipped (γ : (model N).env Γ) (w : Heap N) (K : Finset N) (k : N) (a : Val N)
    (h : w.val k = some a) (bad : ¬ supp (𝔸 := N) a ⊆ supp γ) :
    usable γ w (insert k K) = usable γ w K := by
  simp only [usable, Finset.filter_insert, h, Option.elim_some, ← Val.supp_eq]
  exact ite_eq_right bad

private theorem packed (c : Code N Γ A B) (γ : (model N).env Γ) (x : (model N).ty A) (a : Val N)
    (good : supp (𝔸 := N) a ⊆ supp γ) :
    (supp (𝔸 := N) (fill c γ x a).1 \ supp γ).card ≤ (supp (𝔸 := N) x \ supp γ).card - 1 := by
  rw [fill, ite_eq_left good]
  change (supp (𝔸 := N) (Sum.inr (a, c.hide (c.pick γ x) x) :
    (model N).ty A ⊕ (Val N × (model N).ty B)) \ supp γ).card ≤ _
  rw [right_support, supp_prod]
  let K := supp (𝔸 := N) x \ supp γ
  let H := (supp (𝔸 := N) a ∪ supp (c.hide (c.pick γ x) x)) \ supp γ
  have sub : H ⊆ K \ supp (c.pick γ x) := by
    intro t ht
    obtain ⟨m, n⟩ := Finset.mem_sdiff.mp ht
    have f := (Finset.mem_union.mp m).resolve_left (fun q => n (good q))
    obtain ⟨r, s⟩ := Finset.mem_sdiff.mp (c.absent _ x f)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨r, n⟩, s⟩
  change H.card ≤ K.card - 1
  by_cases empty : supp (𝔸 := N) x ⊆ supp γ
  · have v : K = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr empty
    have r : H ⊆ K := sub.trans Finset.sdiff_subset
    simpa only [v, Finset.card_empty, Nat.zero_sub] using Finset.card_le_card r
  obtain ⟨b, hb, hv⟩ := c.progress γ x empty
  have f : H ⊆ K.erase b := Finset.subset_erase.mpr
    ⟨sub.trans Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (sub h)).2 hv⟩
  change b ∈ K at hb
  rw [← Finset.card_erase_of_mem hb]
  exact Finset.card_le_card f

/-- The writing pass needs no more distinct usable addresses than
the number of argument names absent from the context. -/
private theorem write_pass (ss : List (Var Γ (.base .loc)))
    (h : ∀ γ x w, w ∈ P.sat (γ, x) → keys γ ss ⊆ w.dom ∧
      (supp (𝔸 := N) x \ supp γ).card ≤ (usable γ w (keys γ ss)).card) : Staged P := by
  induction ss generalizing A with
  | nil =>
    apply Staged.visible
    rintro ⟨γ, x⟩ w hw
    have a := (h γ x w hw).2
    change (supp (𝔸 := N) x \ supp γ).card ≤ 0 at a
    exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero a))
  | cons s ss ih =>
    obtain ⟨B, ⟨c⟩⟩ := mask_exists (N := N) (G := (model N).env Γ) A
    let e := writeMask s c
    refine .step e (enabled e (fun _ _ => ⟨_, rfl⟩) ?_) (ih ?_)
    · intro γ x w a
      apply (h γ x w a).1
      rw [keys_cons γ s ss]
      exact Finset.mem_insert_self _ _
    rintro γ y u ⟨x, w, hx, m⟩
    obtain ⟨dom, cap⟩ := h γ x w hx
    rw [keys_cons γ s ss] at dom cap
    obtain ⟨a, b, ha, g, rfl⟩ := update m
    change (y, b) = fill c γ x a at g
    change w.val (key γ s) = some a at ha
    change keys γ ss ⊆ (w.set (key γ s) b).dom ∧
      (supp (𝔸 := N) y \ supp γ).card ≤ (usable γ (w.set (key γ s) b) (keys γ ss)).card
    refine ⟨fun _ ht => Finset.mem_insert_of_mem (dom (Finset.mem_insert_of_mem ht)), ?_⟩
    by_cases good : supp (𝔸 := N) a ⊆ supp γ
    · have dec := packed c γ x a good
      rw [← g] at dec
      dsimp only at dec
      have rem := available_after γ w (keys γ ss) (key γ s) b
      omega
    · rw [fill, ite_eq_right good] at g
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj g
      rw [set_eq_self ha]
      change (supp (𝔸 := N) (Sum.inl x : (model N).ty A ⊕ (Val N × (model N).ty B)) \ supp γ).card ≤ _
      rw [left_support, ← skipped _ _ _ _ _ ha good]
      exact cap

/-- The first pass removes the names already stored at selected cells
without changing the heap. The second pass can reuse the same addresses. -/
private theorem read_pass (ss all : List (Var Γ (.base .loc)))
    (h : ∀ γ x w, w ∈ P.sat (γ, x) → keys γ ss ⊆ w.dom ∧ keys γ all ⊆ w.dom ∧
      (supp (𝔸 := N) x \ (supp γ ∪ stored w (keys γ ss))).card ≤ (usable γ w (keys γ all)).card) :
    Staged P := by
  induction ss generalizing A with
  | nil =>
    apply write_pass all
    intro γ x w hw
    simpa only [keys, List.map_nil, List.toFinset_nil, stored, Finset.biUnion_empty,
      Finset.union_empty] using (h γ x w hw).2
  | cons s ss ih =>
    obtain ⟨B, ⟨c⟩⟩ := mask_exists (N := N) (G := (model N).env Γ) A
    let e := readMask s c
    refine .step e (enabled e (fun _ _ => ⟨_, rfl⟩) ?_) (ih ?_)
    · intro γ x w a
      apply (h γ x w a).1
      rw [keys_cons γ s ss]
      exact Finset.mem_insert_self _ _
    rintro γ y u ⟨x, w, hx, m⟩
    obtain ⟨dom, allDom, cap⟩ := h γ x w hx
    rw [keys_cons γ s ss] at dom cap
    obtain ⟨a, b, ha, g, rfl⟩ := update m
    change (y, b) = (c.hide a x, a) at g
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj g
    rw [set_eq_self ha]
    change w.val (key γ s) = some b at ha
    refine ⟨fun _ ht => dom (Finset.mem_insert_of_mem ht), allDom, (Finset.card_le_card ?_).trans cap⟩
    rw [stored, stored, Finset.biUnion_insert, ha, Option.elim_some, ← Val.supp_eq]
    intro k hk
    obtain ⟨v, f⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨z, d⟩ := Finset.mem_sdiff.mp (c.absent _ x v)
    simp only [Finset.mem_sdiff, Finset.mem_union] at f ⊢
    tauto

theorem stage {ss : List (Var Γ (.base .loc))} (h : Capacity ss P) : Staged P :=
  read_pass ss ss fun γ x w hw => let r := h γ x w hw; ⟨r.1, r.1, r.2⟩

theorem single_iff (s : Var Γ (.base .loc)) : Capacity [s] P ↔
    ∀ γ x w, w ∈ P.sat (γ, x) → ∃ v, w.val ((model N).val (.var s) γ) = some v ∧
      (supp (𝔸 := N) x ⊆ supp γ ∪ v.names ∨ (v.names ⊆ supp γ ∧ (supp (𝔸 := N) x \ supp γ).card ≤ 1)) := by
  have test (γ : (model N).env Γ) (x : (model N).ty A) (w : Heap N) (v : Val N)
      (hv : w.val ((model N).val (.var s) γ) = some v) :
      (supp (𝔸 := N) x \ (supp γ ∪ stored w (keys γ [s]))).card ≤ (usable γ w (keys γ [s])).card ↔
      (supp (𝔸 := N) x ⊆ supp γ ∪ v.names ∨ (v.names ⊆ supp γ ∧ (supp (𝔸 := N) x \ supp γ).card ≤ 1)) := by
    let k : N := (model N).val (.var s) γ
    change w.val k = some v at hv
    have eq : keys γ [s] = {k} := by simp [keys, k]
    rw [eq]
    simp only [usable, stored, Finset.singleton_biUnion, Finset.filter_singleton, hv, Option.elim_some]
    by_cases h : v.names ⊆ supp γ
    · rw [ite_eq_left h, Finset.card_singleton, Finset.union_eq_left.mpr h]
      exact ⟨fun a => .inr ⟨h, a⟩, fun b => b.elim
        (fun a => by rw [Finset.sdiff_eq_empty_iff_subset.mpr a]; exact Nat.zero_le _) And.right⟩
    · simp only [h, ite_false, Finset.card_empty, Nat.le_zero, Finset.card_eq_zero,
        Finset.sdiff_eq_empty_iff_subset, false_and, or_false]
  constructor
  · intro h γ x w hw
    obtain ⟨a, b⟩ := h γ x w hw
    have c : (model N).val (.var s) γ ∈ w.dom := a (by simp [keys])
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ((w.hdom _).mp c)
    exact ⟨v, hv, (test γ x w v hv).1 b⟩
  · intro h γ x w hw
    obtain ⟨v, hv, b⟩ := h γ x w hw
    exact ⟨by simpa [keys] using! Heap.mem_dom_of_eq_some hv, (test γ x w v hv).2 b⟩

end SSA.EntryExchange.Proofs
