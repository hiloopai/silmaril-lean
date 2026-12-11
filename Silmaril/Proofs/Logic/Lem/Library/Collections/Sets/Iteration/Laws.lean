module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Defs

/-! # Least closed extensions and termination of Set iteration -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Proofs

open Semantics.Domain
variable {α : Type} (f : Set α → Set α) (s : Set α) (n : Nat) (F : Set α →o Set α)

theorem step_eq : step f s = s ↔ f s ⊆ s := Set.union_eq_right

theorem zero : bounded f 0 s = s := rfl

theorem succ : bounded f (n+1) s = step f (bounded f n s) :=
  Function.iterate_succ_apply' _ _ _

theorem closed (h : f s ⊆ s) : bounded f n s = s :=
  Function.iterate_fixed ((step_eq f s).mpr h) _

open Classical in
theorem rows :
    bounded f (n+1) s = if f s ⊆ s then s else bounded f n (f s ∪ s) := by
  split
  · exact closed f s _ ‹_›
  · exact Function.iterate_succ_apply _ _ _

open Classical in
theorem unique (g : Nat → Set α → Set α) (z : ∀ x, g 0 x = x)
    (r : ∀ i x, g (i+1) x = if f x ⊆ x then x else g i (f x ∪ x)) :
    g = bounded f := by
  funext i
  induction i with
  | zero => exact funext z
  | succ i ih => funext x; rw [r, ih, rows]

theorem increasing : Monotone (fun i => bounded f i s) :=
  monotone_nat_of_le_succ fun i => by rw [succ]; exact Set.subset_union_right

theorem contains : s ⊆ bounded f n s := increasing f s (Nat.zero_le n)

theorem stable : bounded f (n+1) s = bounded f n s ↔ f (bounded f n s) ⊆ bounded f n s := by
  rw [succ, step_eq]

theorem returns (y : Set α) :
    y ∈ unbounded f s ↔ (∃ i, bounded f i s = y) ∧ f y ⊆ y := by
  classical
  rw [unbounded, Elgot.Part.mem_iter_iff]
  constructor
  · intro h
    induction h with
    | @done a b h =>
      by_cases e : f a ⊆ a
      · have : b = a := by simpa [next, e] using h
        subst b; exact ⟨⟨0, rfl⟩, e⟩
      · simp [next, e] at h
    | @more a a' b h _ ih =>
      by_cases e : f a ⊆ a
      · simp [next, e] at h
      · have : a' = step f a := by simpa [next, e] using h
        subst a'
        obtain ⟨⟨i, hi⟩, hy⟩ := ih
        exact ⟨⟨i+1, (Function.iterate_succ_apply _ _ _).trans hi⟩, hy⟩
  · rintro ⟨⟨i, hi⟩, hy⟩
    induction i generalizing s with
    | zero => rw [zero] at hi; subst s; exact .done (by simp [next, hy])
    | succ i ih =>
      rw [rows] at hi
      split at hi
      · subst s; exact .done (by simp [next, hy])
      · rename_i h
        exact .more (by simp [next, h, step]) (ih _ hi)

open Classical in
theorem agrees (g : Set α → Set α)
    (r : ∀ x, g x = if f x ⊆ x then x else g (f x ∪ x)) {y : Set α} (h : y ∈ unbounded f s) :
    g s = y := by
  obtain ⟨⟨i, hi⟩, hy⟩ := (returns f s y).mp h
  clear h
  induction i generalizing s with
  | zero => rw [zero] at hi; subst s; rw [r, ite_eq_left hy]
  | succ i ih =>
    rw [rows] at hi
    rw [r s]
    split
    · exact (ite_eq_left ‹_›).symm.trans hi
    · exact ih _ ((ite_eq_right ‹_›).symm.trans hi)

theorem unfold_least : F (least F s) ∪ s = least F s :=
  Parameterized.lfp_unfold (body F) s

theorem least_isLeast : IsLeast {x | s ⊆ x ∧ F x ⊆ x} (least F s) :=
  ⟨⟨Set.subset_union_right.trans (unfold_least s F).le,
    Set.subset_union_left.trans (unfold_least s F).le⟩,
   fun _ h => Parameterized.lfp_le (body F) (Set.union_subset h.2 h.1)⟩

theorem bounded_le : bounded F n s ⊆ least F s := by
  induction n with
  | zero => exact (least_isLeast s F).1.1
  | succ i ih =>
    rw [succ]; exact Set.union_subset ((F.monotone ih).trans (least_isLeast s F).1.2) ih

theorem exact_iff :
    bounded F n s = least F s ↔ F (bounded F n s) ⊆ bounded F n s :=
  ⟨fun e => e.symm ▸ (least_isLeast s F).1.2, fun h =>
    le_antisymm (bounded_le s n F) ((least_isLeast s F).2 ⟨contains F s n, h⟩)⟩

theorem returns_least (y : Set α) :
    y ∈ unbounded F s ↔ (∃ i, bounded F i s = least F s) ∧ y = least F s := by
  rw [returns]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    have e := (exact_iff s i F).mpr h
    exact ⟨⟨i, e⟩, e⟩
  · rintro ⟨h, rfl⟩; exact ⟨h, (least_isLeast s F).1.2⟩

/-- A finite bound on new elements suffices even if the seed is infinite.
No monotonicity of the function is required. -/
theorem finite_growth (b : Set α) (fin : b.Finite)
    (inc : ∀ i, bounded f i s \ s ⊆ b) :
    bounded f b.ncard s ∈ unbounded f s := by
  let d i := bounded f i s \ s
  have small i : (d i).Finite := fin.subset (inc i)
  have more i (bad : ¬ f (bounded f i s) ⊆ bounded f i s) : d i ⊂ d (i+1) := by
    rw [Set.ssubset_def]
    refine ⟨fun _ h => ⟨increasing f s (Nat.le_succ _) h.1, h.2⟩, ?_⟩
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp bad
    intro h
    apply hn
    have add : x ∈ bounded f (i+1) s := by rw [succ]; exact .inl hx
    exact (h ⟨add, fun hs => hn (contains f s i hs)⟩).1
  have count i : ¬ f (bounded f i s) ⊆ bounded f i s → i < (d (i+1)).ncard := by
    induction i with
    | zero =>
      intro bad
      exact lt_of_le_of_lt (Nat.zero_le _) (Set.ncard_lt_ncard (more 0 bad) (small 1))
    | succ i ih =>
      intro bad
      have prev : ¬ f (bounded f i s) ⊆ bounded f i s := by
        intro done
        exact bad ((stable f s i).mpr done ▸ done)
      exact lt_of_le_of_lt (ih prev) (Set.ncard_lt_ncard (more (i+1) bad) (small _))
  refine (returns f s _).mpr ⟨⟨_, rfl⟩, ?_⟩
  by_contra bad
  exact (count b.ncard bad).not_ge (Set.ncard_le_ncard (inc _) fin)

open Classical in
theorem partial_rows :
    unbounded f s = if f s ⊆ s then Part.some s else unbounded f (step f s) := by
  apply Part.ext
  intro y
  by_cases h : f s ⊆ s
  · simp [h, returns, closed f s _ h, eq_comm]; rintro rfl; exact h
  · rw [ite_eq_right h, returns, returns]
    constructor
    · rintro ⟨⟨_ | i, eq⟩, hy⟩
      · rw [zero] at eq; exact (h (eq.symm ▸ hy)).elim
      · exact ⟨⟨i, (Function.iterate_succ_apply _ _ _).symm.trans eq⟩, hy⟩
    · rintro ⟨⟨i, eq⟩, hy⟩
      exact ⟨⟨i+1, (Function.iterate_succ_apply _ _ _).trans eq⟩, hy⟩

open Classical in
theorem complete_rows (d : Set α) :
    complete f d s = if f s ⊆ s then s else complete f d (f s ∪ s) := by
  unfold complete
  rw [partial_rows]
  split
  · simp
  · rfl

end Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Proofs
