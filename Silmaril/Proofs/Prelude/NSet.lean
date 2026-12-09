module

public import Silmaril.Prelude.NSet.Defs

/-! Proofs for `Silmaril.Prelude.NSet.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.NSet

open Silmaril

universe u v w

variable {α : Type u} {β : Type v} {ι : Sort w}

theorem nset_iUnion_nonempty_iff (f : ι → NSet α) :
    (⋃ i, (f i : Set α)).Nonempty ↔ Nonempty ι := by
  rw [Set.nonempty_iUnion]
  exact ⟨fun ⟨i, _⟩ => ⟨i⟩, fun ⟨i⟩ => ⟨i, (f i).nonempty⟩⟩

theorem nset_no_lowerBound {s t : NSet α} (hd : Disjoint (s : Set α) t) :
    ¬ ∃ u : NSet α, u ≤ s ∧ u ≤ t := by
  rintro ⟨u, hs, ht⟩
  obtain ⟨a, ha⟩ := u.nonempty
  exact Set.disjoint_left.mp hd (SetLike.coe_subset_coe.mpr hs ha)
    (SetLike.coe_subset_coe.mpr ht ha)

theorem nset_no_inf [Nontrivial α] :
    ¬ ∃ m : NSet α → NSet α → NSet α, ∀ x y, m x y ≤ x ∧ m x y ≤ y := by
  rintro ⟨m, hm⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact nset_no_lowerBound (s := NSet.singleton a) (t := NSet.singleton b)
    (Set.disjoint_singleton.mpr hab) ⟨_, hm _ _⟩

theorem coe_eq_empty_iff (s : NSet' α) : (s : Set α) = ∅ ↔ IsEmpty α := by
  refine ⟨fun h => not_nonempty_iff.mp fun hα => ?_, fun _ => Set.eq_empty_of_isEmpty _⟩
  exact (s.admissible hα).ne_empty h

theorem exists_coe_eq_empty_iff : (∃ s : NSet' α, (s : Set α) = ∅) ↔ IsEmpty α :=
  ⟨fun ⟨s, h⟩ => (coe_eq_empty_iff s).mp h,
    fun _ => ⟨NSet'.univ, Set.eq_empty_of_isEmpty _⟩⟩

theorem eq_univ_of_isEmpty [IsEmpty α] (s : NSet' α) : s = NSet'.univ :=
  SetLike.coe_injective (Subsingleton.elim (α := Set α) _ _)

theorem toNSet'_surjective_iff :
    Function.Surjective (NSet.toNSet' : NSet α → NSet' α) ↔ Nonempty α := by
  constructor
  · intro h
    obtain ⟨s, _⟩ := h NSet'.univ
    exact s.nonempty.elim fun a _ => ⟨a⟩
  · intro _ s
    exact ⟨s.toNSet, rfl⟩

theorem iUnion_admissible_iff (f : ι → NSet' α) :
    (Nonempty α → (⋃ i, (f i : Set α)).Nonempty) ↔ (Nonempty α → Nonempty ι) := by
  refine forall_congr' fun hα => ?_
  rw [Set.nonempty_iUnion]
  exact ⟨fun ⟨i, _⟩ => ⟨i⟩, fun ⟨i⟩ => ⟨i, (f i).admissible hα⟩⟩

theorem image_admissible_iff (f : α → β) (s : NSet' α) :
    (Nonempty β → (f '' (s : Set α)).Nonempty) ↔ (Nonempty β → Nonempty α) := by
  refine forall_congr' fun _ => ?_
  rw [Set.image_nonempty]
  exact ⟨fun ⟨a, _⟩ => ⟨a⟩, fun hα => s.admissible hα⟩

theorem exists_lowerBound_iff (s t : NSet' α) :
    (∃ u : NSet' α, u ≤ s ∧ u ≤ t) ↔
      (Nonempty α → ((s : Set α) ∩ t).Nonempty) := by
  constructor
  · rintro ⟨u, hs, ht⟩ hα
    exact (u.admissible hα).mono
      (Set.subset_inter (SetLike.coe_subset_coe.mpr hs) (SetLike.coe_subset_coe.mpr ht))
  · intro h
    exact ⟨NSet'.interOf s t h, SetLike.coe_subset_coe.mp Set.inter_subset_left,
      SetLike.coe_subset_coe.mp Set.inter_subset_right⟩

theorem no_lowerBound [Nonempty α] {s t : NSet' α} (hd : Disjoint (s : Set α) t) :
    ¬ ∃ u : NSet' α, u ≤ s ∧ u ≤ t := by
  rw [exists_lowerBound_iff]
  intro h
  exact (h inferInstance).ne_empty (Set.disjoint_iff_inter_eq_empty.mp hd)

theorem no_inf [Nontrivial α] :
    ¬ ∃ m : NSet' α → NSet' α → NSet' α, ∀ x y, m x y ≤ x ∧ m x y ≤ y := by
  rintro ⟨m, hm⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact no_lowerBound (s := NSet'.singleton a) (t := NSet'.singleton b)
    (Set.disjoint_singleton.mpr hab) ⟨_, hm _ _⟩

theorem inter?_eq_some_iff {s t u : NSet' α} :
    s.inter? t = some u ↔ (u : Set α) = (s : Set α) ∩ t := by
  unfold NSet'.inter?
  split
  · exact ⟨fun h => by cases h; rfl, fun h => congrArg some (SetLike.coe_injective h.symm)⟩
  · rename_i h
    exact ⟨(nomatch ·), fun hu => (h fun hα => hu ▸ u.admissible hα).elim⟩

theorem inter?_eq_none_iff {s t : NSet' α} :
    s.inter? t = none ↔ Nonempty α ∧ (s : Set α) ∩ t = ∅ := by
  unfold NSet'.inter?
  split
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun hα => (h hα).ne_empty
  · rename_i h
    simp only [true_iff]
    push Not at h
    obtain ⟨hα, he⟩ := h
    exact ⟨hα, he⟩

theorem isGLB_of_inter?_eq_some {s t u : NSet' α} (h : s.inter? t = some u) :
    IsGLB {s, t} u := by
  have hu := inter?_eq_some_iff.mp h
  refine ⟨?_, fun v hv => ?_⟩
  · rintro w (rfl | rfl)
    · exact SetLike.coe_subset_coe.mp (hu ▸ Set.inter_subset_left)
    · exact SetLike.coe_subset_coe.mp (hu ▸ Set.inter_subset_right)
  · have hs : v ≤ s := hv (Set.mem_insert _ _)
    have ht : v ≤ t := hv (Set.mem_insert_of_mem _ rfl)
    exact SetLike.coe_subset_coe.mp (hu ▸ Set.subset_inter (SetLike.coe_subset_coe.mpr hs)
      (SetLike.coe_subset_coe.mpr ht))

end Silmaril.Proofs.Prelude.NSet
