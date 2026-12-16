module

public import Silmaril.SSA.RALockTranslation.Alias.Defs

/-! How initial knowledge affects Neel Krishnaswami's hidden-pointer
example (§8.8). See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine LockNames Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

omit [Infinite A] in
theorem supports_exceptName (b : A) : Supports (↑({b} : Finset A) : Set A) (exceptName b) := by
  refine supports_set fun π hp z hz => ⟨?_, ?_⟩
  · change π • z.1 ≠ Val.name b
    rw [← hp b (by simp), ← Val.smul_name]
    exact (smul_left_cancel_iff π).not.mpr hz.1
  · change π • z.2 = Heap.empty
    rw [hz.2]
    exact NomSepAlg.smul_emp π

omit [Infinite A] in
theorem supports_headRead (x : A) : Supports (↑({x} : Finset A) : Set A) (headRead x) := by
  refine Tree.supports_op (a := (⟨.read, x⟩ : (heapSig A).Act)) (fun π hπ => ?_)
  change (⟨.read, π x⟩ : (heapSig A).Act) = _
  rw [hπ x (by simp)]

/-- For a particular initial K, the triple excluding b holds *exactly*
when b is unknown. An incoming b would have to bind and can be
renamed away from the post. The whole heap remains with the lock. -/
theorem pointer_known (x b : A) (hb : b ≠ x) (K : Finset A) :
    (tracked A).Triple (trackedSection (listFam x) (headRead x))
      {(Heap.empty, Kn.some K)} (knPost (exceptName b)) ↔ b ∉ K := by
  have hq : Supports (↑({b} ∪ supp (listFam x) : Finset A) : Set A)
      (starPost (exceptName b) ((listFam x).sat ())) := by
    rw [Finset.coe_union]
    exact supports_starPost (supports_exceptName b) (fun π hp => (listFam x).funSupports π hp ())
  rw [tracked_at_iff _ _ (listFam_determinate x) (supports_headRead x) (supports_exceptName b)]
  have hx : x ∈ supp (listFam x) := by
    rw [Silmaril.SSA.RetainedNames.TwoReads.list_support]
    simp
  constructor
  · intro tr hk
    have hm : cell2 x b ∈ incoming (listFam x) (supp (Heap.empty : Heap A) ∪ {x} ∪ {b}) K := by
      refine ⟨⟨b, hb, rfl⟩, Finset.disjoint_left.mpr fun a ha ht => ?_⟩
      change a ∈ supp (emp : Heap A) ∪ {x} ∪ {b} at ht
      simp only [NomSepAlg.supp_emp, Finset.empty_union, Finset.mem_union, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ hx)
      · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ hk)
    have hex : (heapMachine A).Exits (headRead x) (cell2 x b) ∅ (.name b) (cell2 x b) := by
      apply exits_op_iff.mpr
      refine ⟨{Res.mk ∅ (Val.name b, cell2 x b)}, ?_, rfl, Finset.empty_subset _,
        Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
      rw [SSA.step_read, cell2_val]
      rfl
    obtain ⟨_, _, _, _, hne, _, _⟩ := tr.exits hq
      ⟨Heap.empty, _, rfl, hm, join_comm (join_emp _)⟩ (join_emp _) hex (Finset.disjoint_empty_left _)
    exact hne.1 rfl
  intro hn
  refine LocalAct.triple Heap.w1 (heap_localAct _) hq ?_
  rintro w ⟨p, _, he, ⟨⟨a, ha, rfl⟩, hd⟩, hj⟩
  have ne : a ≠ b := by
    intro eq
    subst a
    have hf : b ∉ supp (listFam x) := fun h => hb (Finset.mem_singleton.mp (supp_listFam_subset x h))
    exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr
      ⟨mem_supp_cell2 x b, by simp [hn, hf]⟩) (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have ex := Heap.join_val (join_comm hj) (cell2_val x a)
  refine ⟨by rw [SSA.step_read, ex]; exact Option.some_ne_none _, ?_⟩
  intro O B v z ho hm hB _ _
  obtain ⟨_, rfl, rfl⟩ := SSA.read_mem ex ho hm hB
  exact ⟨p, cell2 x a, ⟨fun eq => ne (Val.name.inj eq), he⟩, ⟨a, ha, rfl⟩, hj⟩

/-- The fixed empty known set can validate a triple that fails for
the unrestricted take. -/
theorem empty_known_insufficient (x b : A) (hb : b ≠ x) :
    (tracked A).Triple (trackedSection (listFam x) (headRead x))
      {(Heap.empty, Kn.some ∅)} (knPost (exceptName b)) ∧
    ¬ (heapThreads A).Triple (heapSection (listFam x) (headRead x)) {Heap.empty} (exceptName b) := by
  refine ⟨(pointer_known x b hb ∅).mpr (by simp), fun h => ?_⟩
  have ha := (readings_iff (listFam_determinate x) (supports_headRead x) (supports_exceptName b)).mpr h
  refine (pointer_known x b hb {b}).mp ?_ (Finset.mem_singleton_self b)
  rintro _ rfl
  exact ha _ ⟨rfl, _, rfl⟩

end SSA.RALockTranslation.Proofs
