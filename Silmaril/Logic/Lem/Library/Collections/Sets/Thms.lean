module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Sets

/-! # Extensionality, defined inputs, order independence and positive paths -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets

variable {α β : Type} {s : Set α} {xs ys : List α} (p q : α → Bool)

@[simp] theorem elements_char (s : Set α) : elements (char s) = s := by
  classical
  ext; simp [elements, char]

@[simp] theorem char_elements : char (elements p) = p := by
  classical
  funext x; cases h : p x <;> simp [char, elements, h]

theorem equal_iff : p = q ↔ elements p = elements q :=
  ⟨congrArg _, fun h => by simpa using congrArg char h⟩

theorem union_eq : elements (fun x => p x || q x) = elements p ∪ elements q := by
  ext; simp [elements]

theorem inter_eq : elements (fun x => p x && q x) = elements p ∩ elements q := by
  ext; simp [elements]

theorem diff_eq : elements (fun x => p x && !q x) = elements p \ elements q := by
  ext; simp [elements]

theorem insert_eq [DecidableEq α] (x : α) : elements (insert x p) = {x} ∪ elements p := by
  ext; simp [elements, insert]

theorem fromList_eq [DecidableEq α] (xs : List α) : elements (fromList xs) = {x | x ∈ xs} := by
  ext; simp [elements, fromList]

theorem cases_empty (e : β) (one : α → β) (many : β) : cases ∅ e one many = e := by
  simp [cases]

theorem cases_many (e : β) (one : α → β) (many : β)
    (ne : s ≠ ∅) (ns : ¬ ∃ x, s = {x}) : cases s e one many = many := by
  simp [cases, ne, ns]

theorem choose_mem (h : s.Nonempty) : choose h ∈ s := h.choose_spec

theorem enumerate_spec (h : s.Finite) : Enumerates s (enumerate h) :=
  ⟨Finset.nodup_toList _, by simp [enumerate]⟩

theorem Enumerates.perm (hx : Enumerates s xs) (hy : Enumerates s ys) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup hx.1 hy.1).mpr fun x => (hx.2 x).trans (hy.2 x).symm

theorem Enumerates.length (hx : Enumerates s xs) : xs.length = s.ncard := by
  have h := Proofs.enumerates_iff.mp ⟨xs, hx⟩
  rw [(hx.perm (enumerate_spec h)).length_eq, enumerate, Finset.length_toList, Set.ncard_eq_toFinset_card s h]

theorem folds_unique (f : α → β → β) [LeftCommutative f] {z y y' : β}
    (h : Folds f s z y) (h' : Folds f s z y') : y = y' := by
  obtain ⟨_, hx, rfl⟩ := h
  obtain ⟨_, hy, rfl⟩ := h'
  exact (hx.perm hy).foldr_eq z

theorem closure_contains (r : Set (α × α)) : r ⊆ closure r :=
  fun _ h => Relation.TransGen.single h

theorem closure_trans (r : Set (α × α)) {x y z : α}
    (h : edges (closure r) x y) (g : edges (closure r) y z) : edges (closure r) x z :=
  Relation.TransGen.trans h g

theorem cases_singleton (x : α) (e : β) (one : α → β) (many : β) :
    cases {x} e one many = one x :=
  Proofs.cases_singleton x e one many

theorem enumerates_iff : (∃ xs, Enumerates s xs) ↔ s.Finite :=
  Proofs.enumerates_iff

theorem ordered_unique (h : s.Finite) (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (anti : ∀ a b, le a b → le b a → a = b) :
    Enumerates s xs ∧ xs.Pairwise (fun x y => le x y) ↔ xs = ordered h le :=
  Proofs.ordered_unique h le trans total anti

theorem fromSet_lookup [DecidableEq α] (f : α → β) (m : Map.Table α β)
    (h : Folds (fun k => Map.insert k (f k)) s Map.empty m) (k : α) (v : β) :
    m k = some v ↔ k ∈ s ∧ f k = v :=
  Proofs.fromSet_lookup f m h k v

theorem closure_least (r t : Set (α × α)) (sub : r ⊆ t)
    (trans : ∀ x y z, edges t x y → edges t y z → edges t x z) :
    closure r ⊆ t :=
  Proofs.closure_least r t sub trans

theorem closure_fixed (r : Set (α × α)) :
    closure r = r ↔ ∀ x y z, edges r x y → edges r y z → edges r x z :=
  ⟨fun eq => eq ▸ fun _ _ _ => closure_trans r,
    fun tr => Set.Subset.antisymm (closure_least r r (fun _ a => a) tr) (closure_contains r)⟩

/-- If the endpoints coincide a return edge at the middle point
can also belong to the closure. -/
theorem closure_two (x y z : α) (h : x ≠ z) :
    closure {(x, y), (y, z)} = {(x, y), (x, z), (y, z)} :=
  Proofs.closure_two x y z h

end Silmaril.Logic.Lem.Library.Collections.Sets
