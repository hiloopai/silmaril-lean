module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Defs

public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Proofs

variable {α β : Type} {s : Set α} {xs ys : List α}

theorem cases_singleton (x : α) (e : β) (one : α → β) (many : β) :
    cases {x} e one many = one x := by
  classical
  have h : ∃ y, ({x} : Set α) = {y} := ⟨x, rfl⟩
  rw [cases, ite_eq_right (Set.singleton_ne_empty x), dite_eq_left h]
  exact congrArg one (Set.singleton_injective h.choose_spec.symm)

theorem enumerates_iff : (∃ xs, Enumerates s xs) ↔ s.Finite := by
  constructor
  · rintro ⟨xs, _, h⟩
    exact (List.finite_toSet xs).subset fun x hx => (h x).mpr hx
  · intro h
    exact ⟨enumerate h, Finset.nodup_toList _, by simp [enumerate]⟩

theorem ordered_unique (h : s.Finite) (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (anti : ∀ a b, le a b → le b a → a = b) :
    Enumerates s xs ∧ xs.Pairwise (fun x y => le x y) ↔ xs = ordered h le := by
  have perm := List.mergeSort_perm (enumerate h) le
  have enum : Enumerates s (ordered h le) :=
    ⟨perm.nodup_iff.mpr (Finset.nodup_toList _), fun x => perm.mem_iff.trans (by simp [enumerate])⟩
  have sorted := List.pairwise_mergeSort trans total (enumerate h)
  constructor
  · rintro ⟨ex, sx⟩
    exact List.Perm.eq_of_pairwise (fun a b _ _ => anti a b) sx sorted
      ((List.perm_ext_iff_of_nodup ex.1 enum.1).mpr fun a => (ex.2 a).trans (enum.2 a).symm)
  · rintro rfl
    exact ⟨enum, sorted⟩

theorem fromSet_lookup [DecidableEq α] (f : α → β) (m : Map.Table α β)
    (h : Folds (fun k => Map.insert k (f k)) s Map.empty m) (k : α) (v : β) :
    m k = some v ↔ k ∈ s ∧ f k = v := by
  obtain ⟨xs, ⟨nd, hx⟩, rfl⟩ := h
  rw [← hx]
  clear hx nd
  induction xs with
  | nil => simp [Map.empty]
  | cons x xs ih =>
    rw [List.foldr_cons, Map.insert, Function.update_apply]
    by_cases e : k = x
    · subst x; simp
    · simp [e, ih]

theorem closure_least (r t : Set (α × α)) (sub : r ⊆ t)
    (trans : ∀ x y z, edges t x y → edges t y z → edges t x z) :
    closure r ⊆ t := by
  rintro ⟨x, z⟩ (h : Relation.TransGen (edges r) x z)
  induction h with
  | single h => exact sub h
  | tail _ h ih => exact trans _ _ _ ih (sub h)

theorem closure_two (x y z : α) (h : x ≠ z) :
    closure {(x, y), (y, z)} = {(x, y), (x, z), (y, z)} := by
  refine Set.Subset.antisymm (closure_least _ _ (by simp [Set.insert_subset_iff]) ?_) ?_
  · simp only [edges, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    grind
  · let r : Set (α × α) := {(x, y), (y, z)}
    have hxy : Relation.TransGen (edges r) x y := .single (by simp [edges, r])
    have hyz : Relation.TransGen (edges r) y z := .single (by simp [edges, r])
    exact Set.insert_subset hxy (Set.insert_subset (hxy.trans hyz) (Set.singleton_subset_iff.mpr hyz))

end Silmaril.Logic.Lem.Library.Collections.Sets.Proofs
