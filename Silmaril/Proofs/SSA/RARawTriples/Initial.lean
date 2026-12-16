module

public import Silmaril.SSA.RARawTriples.Defs

/-! Nonempty initial states for Krishnaswami's well-formed raw stores. -/

public section

namespace Silmaril.Proofs.SSA.RARawTriples

open _root_.SSA Nom RA SepAlg Silmaril.SSA.RARawTriples
variable {A : Type} [DecidableEq A]

private theorem initial_view (D : Finset A) (h : Heap A) {a : A} {c : Cell A (Val A)}
    {V : View A} (he : (initial D h).val a = some c) (hv : c.HasView V) : V = View.zero := by
  by_cases ha : a ∈ D
  · simp only [initial, ha, ↓reduceIte, Option.some.injEq] at he
    subst c
    exact hv
  · simp only [initial, ha, ↓reduceIte] at he
    cases eq : h.val a with
    | none => simp [eq] at he
    | some v =>
      rw [eq, Option.map_some] at he
      obtain rfl := Option.some.inj he
      obtain ⟨t, u, hu⟩ := hv
      rw [Hist.add_msg] at hu
      by_cases ht : t = 0
      · rw [ite_eq_left ht] at hu
        exact (Prod.mk.inj (Option.some.inj hu)).2.symm
      · rw [ite_eq_right ht] at hu
        cases hu

theorem initial_wf (D : Finset A) (h : Heap A) : WF (initial D h) := by
  intro a c V he hv x H hx
  rw [initial_view D h he hv]
  by_cases hD : x ∈ D
  · simp [initial, hD] at hx
  · cases eq : h.val x with
    | none => simp [initial, hD, eq] at hx
    | some v =>
      simp only [initial, hD, ↓reduceIte, eq, Option.map_some, Option.some.injEq, Cell.hist.injEq] at hx
      rw [← hx]
      exact Option.some_ne_none _

theorem initial_sc (τ : A) (h : Heap A) (ht : h.val τ = none) : SC (initial {τ} h) τ h.val := by
  refine ⟨View.zero, by simp [initial], ht, fun y hy => ?_⟩
  cases eq : h.val y with
  | none => exact Or.inl ⟨rfl, by simp [initial, hy, eq]⟩
  | some v =>
    refine Or.inr ⟨v, Hist.empty.add 0 (v, View.zero), View.zero, rfl, by simp [initial, hy, eq],
      ⟨Option.some_ne_none _, fun t ht' => ?_⟩, rfl⟩
    by_cases e : t = 0
    · exact Nat.le_of_eq e
    · rw [Hist.add_msg, ite_eq_right e] at ht'
      exact (ht' rfl).elim

theorem scA_nonempty_iff (τ : A) (h : Heap A) :
    (scA τ h.val).Nonempty ↔ h.val τ = none := by
  constructor
  · rintro ⟨_, _, _, ht, -⟩
    exact ht
  · exact fun ht => ⟨⟨_, initial_wf {τ} h⟩, initial_sc τ h ht⟩

theorem initial_join (D E : Finset A) (h k : Heap A) (hd : Disjoint (D ∪ h.dom) (E ∪ k.dom)) :
    Join (initial D h) (initial E k) (initial (D ∪ E) (Heap.union h k)) := by
  have sep (x : A) : (x ∉ D ∧ h.val x = none) ∨ (x ∉ E ∧ k.val x = none) := by
    by_cases hx : x ∈ D ∪ h.dom
    · right
      have hn := Finset.disjoint_left.mp hd hx
      simpa only [Finset.mem_union, k.hdom, not_or, not_not] using hn
    · left
      simpa only [Finset.mem_union, h.hdom, not_or, not_not] using hx
  refine ⟨fun x => ?_, Store.ext_val (funext fun x => ?_)⟩
  · rcases sep x with ⟨hd, he⟩ | ⟨hd, he⟩
    · exact Or.inl (by simp [initial, hd, he])
    · exact Or.inr (by simp [initial, hd, he])
  · rw [Store.union_val]
    rcases sep x with ⟨hd, he⟩ | ⟨hd, he⟩
    · simp [initial, Heap.union_val, hd, he]
    · simp [initial, Heap.union_val, hd, he]

end Silmaril.Proofs.SSA.RARawTriples
