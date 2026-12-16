module

public import Silmaril.Proofs.SSA.RestrictiveExits.Correspondence

/-! The graph of live cells is bijective. Pointers in values may alias on
the abstract side even when their machine names differ. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Proofs.Allocation

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace World

structure Cells (w : World 𝔸) (h g : Heap 𝔸) : Prop where
  forth : ∀ {a v}, h.val a = some v → ∃ b t, w.link a b ∧ w.value v t ∧ g.val b = some t
  back : ∀ {b t}, g.val b = some t → ∃ a v, w.link a b ∧ h.val a = some v
  inj : ∀ {a x b}, a ∈ h.dom → x ∈ h.dom → w.link a b → w.link x b → a = x

namespace Cells

variable {w u : World 𝔸} {h g : Heap 𝔸} {a b : 𝔸} {v t : Val 𝔸}

omit [Infinite 𝔸] [DecidableEq 𝔸] in
theorem hit (ha : a ∈ h.dom) : ∃ v, h.val a = some v :=
  Option.ne_none_iff_exists'.mp ((h.hdom a).mp ha)

omit [Infinite 𝔸] [DecidableEq 𝔸] in
theorem mono (r : w.Cells h g) (m : w ≤ u) : u.Cells h g where
  forth e := by
    obtain ⟨b, t, k, q, f⟩ := r.forth e
    exact ⟨b, t, m k, value_mono m q, f⟩
  back e := by
    obtain ⟨a, v, k, f⟩ := r.back e
    exact ⟨a, v, m k, f⟩
  inj ha hx ka kx := by
    obtain ⟨_, ea⟩ := hit ha
    obtain ⟨_, ex⟩ := hit hx
    obtain ⟨_, _, la, _, _⟩ := r.forth ea
    obtain ⟨_, _, lx, _, _⟩ := r.forth ex
    exact r.inj ha hx (((m la).2.symm.trans ka.2) ▸ la) (((m lx).2.symm.trans kx.2) ▸ lx)

theorem self (h : Heap 𝔸) : (initial (supp h)).Cells h h where
  forth e := ⟨_, _, ⟨h.dom_subset_supp (Heap.mem_dom_of_eq_some e), rfl⟩,
    value_self _ (Heap.supp_val_subset e), e⟩
  back e := ⟨_, _, ⟨h.dom_subset_supp (Heap.mem_dom_of_eq_some e), rfl⟩, e⟩
  inj _ _ k l := k.2.trans l.2.symm

omit [Infinite 𝔸] [DecidableEq 𝔸] in
theorem unique (r : w.Cells h g) {g'} (s : w.Cells h g') : g = g' := by
  have forward {g g' : Heap 𝔸} (r : w.Cells h g) (s : w.Cells h g')
      {b t} (e : g.val b = some t) : g'.val b = some t := by
    obtain ⟨a, v, k, f⟩ := r.back e
    obtain ⟨_, _, l, p, i⟩ := r.forth f
    obtain ⟨_, _, m, q, j⟩ := s.forth f
    rw [l.2.symm.trans k.2, e] at i
    rw [m.2.symm.trans k.2, ← value_unique p q, ← i] at j
    exact j
  apply Heap.ext_val
  funext b
  cases e : g.val b with
  | some t => exact (forward r s e).symm
  | none =>
    cases f : g'.val b with
    | none => rfl
    | some t => rw [forward s r f] at e; cases e

omit [Infinite 𝔸] in
theorem update (r : w.Cells h g) (k : w.link a b) (q : w.value v t)
    (uniqueAt : ∀ x ∈ h.dom, w.link x b → x = a) :
    w.Cells (h.set a v) (g.set b t) := by
  constructor
  · intro x z e
    rw [Heap.set_val] at e
    by_cases hx : x = a
    · subst x
      simp only [↓reduceIte, Option.some.injEq] at e
      exact ⟨b, t, k, e ▸ q, by simp [Heap.set_val]⟩
    rw [ite_eq_right hx] at e
    obtain ⟨y, u, l, p, f⟩ := r.forth e
    have hy : y ≠ b := fun eq => hx (uniqueAt _ (Heap.mem_dom_of_eq_some e) (eq ▸ l))
    exact ⟨y, u, l, p, by rw [Heap.set_val, ite_eq_right hy, f]⟩
  · intro y z e
    by_cases hy : y = b
    · subst y
      exact ⟨a, v, k, by simp [Heap.set_val]⟩
    rw [Heap.set_val, ite_eq_right hy] at e
    obtain ⟨x, u, l, f⟩ := r.back e
    have hx : x ≠ a := fun eq => hy (l.2.symm.trans (eq ▸ k.2))
    exact ⟨x, u, l, by rw [Heap.set_val, ite_eq_right hx, f]⟩
  · intro x y z hx hy lx ly
    rcases Finset.mem_insert.mp hx with ex|hx <;> rcases Finset.mem_insert.mp hy with ey|hy
    · exact ex.trans ey.symm
    · subst x; exact (uniqueAt _ hy ((lx.2.symm.trans k.2) ▸ ly)).symm
    · subst y; exact uniqueAt _ hx ((ly.2.symm.trans k.2) ▸ lx)
    · exact r.inj hx hy lx ly

omit [Infinite 𝔸] in
theorem erase (r : w.Cells h g) (k : w.link a b) (ha : a ∈ h.dom) :
    w.Cells (h.erase a) (g.erase b) := by
  constructor
  · intro x z e
    have hx := (Finset.mem_erase.mp (Heap.mem_dom_of_eq_some e)).1
    rw [Heap.erase_val, ite_eq_right hx] at e
    obtain ⟨y, u, l, p, f⟩ := r.forth e
    have hy : y ≠ b := fun eq => hx (r.inj (Heap.mem_dom_of_eq_some e) ha (eq ▸ l) k)
    exact ⟨y, u, l, p, by rw [Heap.erase_val, ite_eq_right hy, f]⟩
  · intro y z e
    have hy := (Finset.mem_erase.mp (Heap.mem_dom_of_eq_some e)).1
    rw [Heap.erase_val, ite_eq_right hy] at e
    obtain ⟨x, u, l, f⟩ := r.back e
    have hx : x ≠ a := fun eq => hy (l.2.symm.trans (eq ▸ k.2))
    exact ⟨x, u, l, by rw [Heap.erase_val, ite_eq_right hx, f]⟩
  · exact fun hx hy => r.inj (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2

end Cells
end World
end Silmaril.SSA.RestrictiveExits.Proofs.Allocation
