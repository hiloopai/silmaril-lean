module

public import Silmaril.SSA.BaseObservations.Names.Defs
import Silmaril.Proofs.SSA.BaseObservations.Family

public section

namespace SSA.BaseObservations.Names.Proofs

open Nom SepAlg
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

private theorem bounded {A W : Type} [Nominal N A] [Nominal N W] (F : Fam N A W)
    (D : Finset N) (h : FunSupports (↑D : Set N) F.sat) : supp (𝔸 := N) F ⊆ D := by
  apply supp_subset
  intro π hπ
  ext x : 2
  rw [Fam.smul_sat, h π hπ, smul_inv_smul]

private theorem cells_mem {g : Bool} {v : Val N} {x : N} {p : Heap N} :
    p ∈ (cells g v).sat x ↔ p = Heap.single x v ∧ (g = true → x ∉ supp (𝔸 := N) v) := by
  simp only [cells]
  split <;> simp_all

theorem cells_support (g : Bool) (v : Val N) : supp (𝔸 := N) (cells g v) = supp v := by
  refine Finset.Subset.antisymm (bounded _ _ (supports_cells g v)) (supp_subset ?_)
  intro π hπ
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) v)
  have hp : Heap.single x v ∈ (cells g v).sat x := cells_mem.mpr ⟨rfl, fun _ => hx⟩
  have e := (cells_mem.mp (Fam.smul_mem hπ hp)).1
  rw [Heap.smul_single] at e
  change Heap.single (π x) (π • v) = Heap.single (π x) v at e
  simpa [Heap.single_val] using congrArg (fun w => w.val (π x)) e

private theorem bound (g : Bool) (v : Val N) (x : N) :
    supp (𝔸 := N) (x, Heap.single x v) \ supp (cells g v) = {x} \ supp v := by
  rw [cells_support, supp_prod, supp_name, Heap.supp_single]
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  tauto

theorem allocation_iff (g : Bool) (v : Val N) (w : Heap N) :
    (heapMachine N).step ⟨HKind.alloc, v⟩ w = some (inhaleSet (cells g v) w) ↔
      g = true ∨ supp (𝔸 := N) v ⊆ w.dom := by
  constructor
  · intro he
    by_cases hg : g = true
    · exact Or.inl hg
    right
    intro x hx
    by_contra hn
    have e : supp (𝔸 := N) (x, Heap.single x v) \ supp (cells g v) = ∅ := by
      rw [bound, Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
      exact hx
    have h : Res.mk ∅ (x, w.set x v) ∈ inhaleSet (cells g v) w :=
      ⟨x, _, _, cells_mem.mpr ⟨rfl, fun h => (hg h).elim⟩, Heap.join_single hn v,
        by rw [e]; exact disjoint_bot_left, by rw [e]⟩
    exact (alloc_mem he h (Finset.empty_subset _) disjoint_bot_left disjoint_bot_left).2.2.1 hx
  · intro ha
    rw [step_alloc]
    congr 1
    ext o
    constructor
    · rintro ⟨x, hw, hv, rfl⟩
      have e : supp (𝔸 := N) (x, Heap.single x v) \ supp (cells g v) = {x} := by
        rw [bound, Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_singleton_left.mpr hv)]
      exact ⟨x, _, _, cells_mem.mpr ⟨rfl, fun _ => hv⟩,
        Heap.join_single (fun h => hw (Heap.dom_subset_supp w h)) v,
        by rw [e]; exact Finset.disjoint_singleton_left.mpr hw, by rw [e]⟩
    · rintro ⟨x, p, t, hp, hj, hd, rfl⟩
      obtain ⟨rfl, hx⟩ := cells_mem.mp hp
      have hn : x ∉ w.dom := by
        have dis : Disjoint w.dom (Heap.single x v).dom := hj.1
        simpa using dis
      have hv : x ∉ supp (𝔸 := N) v := ha.elim hx (fun h k => hn (h k))
      have e : supp (𝔸 := N) (x, Heap.single x v) \ supp (cells g v) = {x} := by
        rw [bound, Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_singleton_left.mpr hv)]
      rw [e] at hd
      exact ⟨x, Finset.disjoint_singleton_left.mp hd, hv, by rw [e, join_func hj (Heap.join_single hn v)]⟩

private theorem share_join (l x : N) :
    Join (FMap.single l (half x)) (FMap.single l (half x)) (FMap.single l (LCell.full false x)) := by
  apply FMap.join_iff.mpr
  intro y
  by_cases he : y = l
  · subst y
    simp only [FMap.val_single_self]
    change Cell.cjoin (half x) (half x) (LCell.full false x)
    rw [LCell.cjoin_iff]
    norm_num [half, LCell.full]
  · simp only [FMap.val_single_of_ne he]
    rfl

theorem matching_half (l x : N) (hx : x ≠ l) :
    let w := FMap.single l (half x)
    w ∈ (halves l).sat x ∧ Join w w (FMap.single l (LCell.full false x)) ∧
      inhaleSet (halves l) w = ∅ := by
  have hf : supp (𝔸 := N) (halves l) ⊆ {l} := by
    apply bounded
    intro π h y
    change π • ({FMap.single l (half y)} : Set (ShareHeap N)) = _
    rw [Set.smul_set_singleton, FMap.smul_single, h l (Finset.mem_singleton_self l)]
    rfl
  refine ⟨rfl, share_join l x, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro o ⟨y, p, v, rfl, j, hd, _⟩
  obtain ⟨_, hj, _⟩ := FMap.join_val_some j (FMap.val_single_self l _) (FMap.val_single_self l _)
  have e : x = y := (LCell.cjoin_iff.mp hj).1
  subst y
  have hw : x ∈ supp (𝔸 := N) (FMap.single l (half x)) := by
    apply FMap.supp_val_subset (FMap.val_single_self l (half x))
    rw [LCell.supp_eq]
    exact (supp_name x).symm ▸ Finset.mem_singleton_self x
  rw [supp_prod] at hd
  exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hw,
    fun h => hx (Finset.mem_singleton.mp (hf h))⟩) hw

theorem shares_not_W2 (N : Type) [DecidableEq N] [Infinite N] :
    NomSepAlg.W1 N (ShareHeap N) ∧ ¬ NomSepAlg.W2 N (ShareHeap N) := by
  refine ⟨FMap.w1, fun hw => ?_⟩
  obtain ⟨l, x, h⟩ := exists_pair_ne N
  obtain ⟨hm, hj, hd⟩ := matching_half l x h.symm
  exact (inhaleSet_nonempty hw (halves l) hm ⟨_, hj⟩).ne_empty hd

theorem address_identity (f : N → N) (he : ∀ (π : FinPerm N) a, f (π a) = π (f a)) :
    f = id := by
  funext a
  have k := supp_map_subset (𝔸 := N) f he a
  simpa only [supp_name, Finset.singleton_subset_iff, Finset.mem_singleton, id_eq] using k

theorem discrete_constant {X : Type} (f : N → X) (he : ∀ (π : FinPerm N) a, f (π a) = f a) :
    ∃ c, f = fun _ => c := by
  obtain ⟨a, _⟩ := Infinite.exists_notMem_finset (∅ : Finset N)
  exact ⟨f a, funext fun b => by simpa using he (FinPerm.swap a b) a⟩

theorem address_test {X : Type} (f : N → N → X)
    (he : ∀ (π : FinPerm N) a b, f (π a) (π b) = f a b) :
    ∃ u v, ∀ a b, f a b = if a = b then u else v := by
  obtain ⟨c, d, h⟩ := exists_pair_ne N
  refine ⟨f c c, f c d, fun a b => ?_⟩
  let π := FinPerm.swap a c
  have e : π a = c := FinPerm.swap_apply_left _ _
  by_cases k : a = b
  · subst b
    simpa only [e, ↓reduceIte] using (he π a a).symm
  · have hn : c ≠ π b := fun j => k (π.injective (e.trans j))
    rw [ite_eq_right k, ← he π, e, ← he (FinPerm.swap (π b) d)]
    rw [FinPerm.swap_apply_of_ne_of_ne hn h, FinPerm.swap_apply_left]

theorem no_location_constant (a : N) : ¬ ∀ π : FinPerm N, π a = a := by
  intro h
  obtain ⟨b, hb⟩ := exists_ne a
  exact hb ((FinPerm.swap_apply_left a b).symm.trans (h (FinPerm.swap a b)))

theorem cofinite_iff {W : Type} [Nominal N W] (F : Fam N N W) (w : W) :
    (∃ D : Finset N, ∀ x ∉ D, w ∈ F.sat x) ↔
      ∀ x ∉ supp (𝔸 := N) F ∪ supp w, w ∈ F.sat x := by
  constructor
  · rintro ⟨D, h⟩ x hx
    let K := supp (𝔸 := N) F ∪ supp w
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (K ∪ D)
    let π := FinPerm.swap y x
    have fix (a : N) (ha : a ∈ K) : π a = a :=
      FinPerm.swap_apply_of_ne_of_ne (fun e => hy (Finset.mem_union_left _ (e ▸ ha)))
        (fun e => hx (e ▸ ha))
    have hk := Fam.smul_mem (fun a ha => fix a (Finset.mem_union_left _ ha))
      (h y (fun hh => hy (Finset.mem_union_right K hh)))
    rw [supp_supports w π (fun a ha => fix a (Finset.mem_union_right _ ha))] at hk
    change w ∈ F.sat (π y) at hk
    rwa [show π y = x from FinPerm.swap_apply_left _ _] at hk
  · exact fun h => ⟨_, h⟩

theorem extension_exact (P : Set (Heap N)) (he : P.Subsingleton)
    (hu : ∀ h ∈ P, ∀ g w, Join h g w → w ∈ P) : P = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro h hh
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset h.dom
  have j := Heap.join_single hx (.num 0)
  have e := he hh (hu _ hh _ _ j)
  rw [← e] at j
  exact hx (mem_dom_left (join_comm j) (by simp))

theorem unsupported_union :
    ∃ P : ℕ → Set (Heap ℕ), (∀ i, ∃ D : Finset ℕ, Supports (↑D : Set ℕ) (P i)) ∧
      ¬ ∃ D : Finset ℕ, Supports (↑D : Set ℕ) (⋃ i, P i) := by
  let P : ℕ → Set (Heap ℕ) := fun i => {Heap.single (2*i) (.num 0)}
  refine ⟨P, ?_, ?_⟩
  · intro i
    refine ⟨{2*i}, fun π h => ?_⟩
    rw [show P i = {_} from rfl, Set.smul_set_singleton, Heap.smul_single,
      Val.smul_num, h _ (Finset.mem_singleton_self _)]
  · rintro ⟨D, h⟩
    obtain ⟨k, hkD⟩ := Infinite.exists_notMem_finset (D.image (· / 2))
    let π := FinPerm.swap (2*k) (2*k+1)
    have fix (x : ℕ) (hx : x ∈ D) : π x = x := by
      have hn : x / 2 ≠ k := fun he => hkD (Finset.mem_image.mpr ⟨x, hx, he⟩)
      apply FinPerm.swap_apply_of_ne_of_ne <;> omega
    have hk : Heap.single (2*k) (.num 0) ∈ ⋃ i, P i := Set.mem_iUnion.mpr ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.smul_mem fix hk)
    change π • Heap.single _ _ = Heap.single _ _ at hi
    rw [Heap.smul_single, show π (2*k) = 2*k+1 from FinPerm.swap_apply_left _ _] at hi
    have eq := congrArg Heap.dom hi
    simp only [Heap.single_dom, Finset.singleton_inj] at eq
    omega

theorem frame_witness (keep : Bool) (l : N) :
    let Q : Set ((Unit ⊕ Unit) × Heap N) := {v | v.1 = .inl ()}
    Supports (∅ : Set N) Q ∧ emp ∈ splitPre keep (frameChoice l) Q ∧
      emp ∉ framedPre keep (frameChoice l) Q ∅ := by
  refine ⟨supports_set ?_, ⟨⟨.inl (), emp, emp, join_emp _, rfl⟩, ?_⟩, ?_⟩
  · rintro π _ ⟨x, h⟩ rfl
    rfl
  · rintro (x | x) r p hj hp
    · rfl
    · change p = Heap.single l (.num 0) at hp
      subst p
      have hn : l ∈ (emp : Heap N).dom := mem_dom_left (join_comm hj) (by simp)
      exact (Finset.notMem_empty l hn).elim
  · intro H
    let g := Heap.single l (.num 0)
    obtain ⟨t, _, h⟩ := H.2 g g (join_comm (join_emp g)) (.inr ()) emp g
      (join_comm (join_emp g)) rfl disjoint_bot_right
    cases h

omit [Infinite N] in
theorem finite_or_cofinite (U : Set N) (D : Finset N) (h : Supports (↑D : Set N) U) :
    U ⊆ (↑D : Set N) ∨ (↑D : Set N)ᶜ ⊆ U := by
  by_cases k : U ⊆ (↑D : Set N)
  · exact Or.inl k
  right
  obtain ⟨a, ha, hd⟩ := Set.not_subset.mp k
  intro b hb
  let π := FinPerm.swap a b
  have e (x : N) (hx : x ∈ D) : π x = x :=
    FinPerm.swap_apply_of_ne_of_ne (fun h => hd (h ▸ hx)) (fun h => hb (h ▸ hx))
  have m := h.smul_mem e ha
  change π a ∈ U at m
  rwa [show π a = b from FinPerm.swap_apply_left _ _] at m

end SSA.BaseObservations.Names.Proofs
