module

public import Silmaril.Logic.Lem.Library.Lists.Equality.Defs

public section
namespace Silmaril.Logic.Lem.Library.Lists.Equality.Proofs
variable {α β : Type} {eq : α → α → Bool}

theorem listEqual (h : Structural eq) (l r : List α) :
    Classes.Examples.listEqualBy eq l r = true ↔ l = r := by
  unfold Structural at h
  induction l generalizing r <;> cases r <;> simp_all [Classes.Examples.listEqualBy]

theorem elem (h : Structural eq) (x : α) (xs : List α) : xs.any (eq x) = true ↔ x ∈ xs := by
  unfold Structural at h
  simp [List.any_eq_true, h]

theorem prefix_iff (h : Structural eq) (l r : List α) : isPrefixOf eq l r = true ↔ l.IsPrefix r := by
  unfold Structural at h
  induction l generalizing r <;> cases r <;> simp_all [isPrefixOf]

theorem distinct_iff (h : Structural eq) (xs : List α) : allDistinct eq xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [allDistinct]
  | cons x xs ih =>
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih]
    simp only [← Bool.not_eq_true, elem h]

theorem lookup_eq [DecidableEq α] (h : Structural eq) (k : α) (xs : List (α × β)) :
    lookupBy eq k xs = xs.lookup k := by
  unfold Structural at h
  induction xs with
  | nil => rfl
  | cons kv xs ih =>
    rcases kv with ⟨key, v⟩
    have same : eq k key = (k == key) := Bool.eq_iff_iff.mpr ((h _ _).trans beq_iff_eq.symm)
    simp only [lookupBy, List.find?, List.lookup_cons, same]
    cases k == key
    · exact ih
    · rfl

theorem deleteFirst_eq [DecidableEq α] (h : Structural eq) (x : α) (xs : List α) :
    deleteFirst (eq x) xs = if x ∈ xs then some (xs.erase x) else none := by
  unfold Structural at h
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases e : x = y
    · subst y
      simp [deleteFirst, h]
    · by_cases m : x ∈ ys <;> simp [deleteFirst, ih, h, e, Ne.symm e, m]

theorem permutation_iff (h : Structural eq) (xs ys : List α) :
    isPermutationBy eq xs ys = true ↔ xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil => simp [isPermutationBy]
  | cons x xs ih =>
    rw [isPermutationBy, deleteFirst_eq h]
    by_cases m : x ∈ ys
    · simp only [ite_eq_left m, ih]
      exact ⟨fun hp => (hp.cons x).trans (List.perm_cons_erase m).symm,
        fun hp => by simpa using hp.erase x⟩
    · simp only [ite_eq_right m, Bool.false_eq_true, false_iff]
      exact fun hp => m (hp.mem_iff.mp (List.mem_cons_self ..))

end Silmaril.Logic.Lem.Library.Lists.Equality.Proofs
