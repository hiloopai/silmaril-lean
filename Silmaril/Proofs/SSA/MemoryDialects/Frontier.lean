module

public import Silmaril.SSA.MemoryDialects.History.Defs

/-! Numerical view operations on acquired histories. -/

public section
namespace Silmaril.Proofs.SSA.MemoryDialects.History
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.History

variable {V : Type} {p q : Past V}

theorem frontier_le (f : p.Finite) (a k : Nat) :
    frontier f a ≤ k ↔ ∀ x ∈ p, x.addr = a → x.rank < k := by
  simp only [frontier, Finset.sup_le_iff, Set.Finite.mem_toFinset]
  constructor
  · intro h x hx eq
    simpa [eq, Nat.add_one_le_iff] using h x hx
  · intro h x hx
    by_cases eq : x.addr = a
    · simpa [eq, Nat.add_one_le_iff] using h x hx eq
    · simp [eq]

theorem source_iff (base : Heap V) (f : p.Finite) (x : Write V) :
    Source base q p x.addr (some x.value) (some x) ↔
      x ∈ q ∧ frontier f x.addr ≤ x.rank + 1 := by
  rw [frontier_le]
  constructor
  · intro see
    generalize x.addr = a, some x.value = v at see
    cases see with
    | message has eq bound =>
      subst a
      exact ⟨has, fun y hy e => Nat.lt_succ_of_le (bound y hy e)⟩
  · rintro ⟨hx, bound⟩
    exact .message hx rfl (fun y hy e => Nat.le_of_lt_succ (bound y hy e))

theorem frontier_support (f : p.Finite) :
    ∃ addresses : Finset Nat, ∀ a, frontier f a ≠ 0 → a ∈ addresses := by
  refine ⟨f.toFinset.image Write.addr, fun a ne => ?_⟩
  by_contra bad
  apply ne
  apply Nat.eq_zero_of_le_zero
  apply (frontier_le f a 0).mpr
  exact fun x hx eq => (bad (Finset.mem_image.mpr ⟨x, f.mem_toFinset.mpr hx, eq⟩)).elim

theorem frontier_union (f : p.Finite) (g : q.Finite) (a : Nat) :
    frontier (f.union g) a = max (frontier f a) (frontier g a) := by
  classical
  unfold frontier
  rw [Set.Finite.toFinset_union f g, Finset.sup_union]

theorem frontier_publish (f : p.Finite) (x : Write V)
    (later : ∀ y ∈ p, y.addr = x.addr → y.rank < x.rank) :
    frontier (f.insert x) = Function.update (frontier f) x.addr (x.rank + 1) := by
  classical
  funext a
  have bound := (frontier_le f x.addr x.rank).mpr later
  unfold frontier
  rw [Set.Finite.toFinset_insert, Finset.sup_insert]
  by_cases eq : a = x.addr
  · subst a
    simp only [ite_eq_left, Function.update_self]
    exact max_eq_left (le_trans bound (Nat.le_succ _))
  · simp [eq, Ne.symm eq]

theorem endpoint_exists {r : State V} (finite : r.issued.Finite) : ∃ s, Endpoint r s := by
  classical
  have has (a : Nat) : ∃ val src, Source r.base.heap r.issued r.issued a val src := by
    let ws := finite.toFinset.filter (fun x => x.addr = a)
    have mem (x : Write V) : x ∈ ws ↔ x ∈ r.issued ∧ x.addr = a := by simp [ws]
    by_cases ne : ws.Nonempty
    · obtain ⟨x, hx, mx⟩ := Finset.exists_mem_eq_sup ws ne Write.rank
      obtain ⟨hx, he⟩ := (mem _).mp hx
      refine ⟨_, _, .message hx he (fun y hy eq => ?_)⟩
      exact mx ▸ Finset.le_sup ((mem y).mpr ⟨hy, eq⟩)
    · exact ⟨_, _, .initial (fun x hx eq => ne ⟨x, (mem x).mpr ⟨hx, eq⟩⟩)⟩
  exact ⟨⟨fun a => (has a).choose, r.base.control⟩, rfl, fun a => (has a).choose_spec⟩

variable [DecidableEq V] {r r' : State V} {es : List (Event V)}

private theorem finite_path (path : (ra V).Path r es r') (f : r.issued.Finite) : r'.issued.Finite := by
  induction path with
  | nil => exact f
  | silent bad => exact False.elim bad
  | visible step _ ih =>
    apply ih
    change Step _ _ _ at step
    cases step with
    | sync | direct => exact f
    | @read _ _ _ src => cases src <;> exact f
    | write x => exact f.insert x

theorem reachable_finite {s : World V} (path : (ra V).Path (initial s) es r) : r.issued.Finite :=
  finite_path path Set.finite_empty

end Silmaril.Proofs.SSA.MemoryDialects.History
