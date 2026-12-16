module

public import Silmaril.SSA.HavocDerivations.Response.Thms

/-! # A refill test stable under precise enlargement

New proof about Neel Krishnaswami's *ssa-v2*, concurrent equations §4.8.
See NOTICES/KrishnaswamiSSA. A determinate family containing every
valuation of two fixed keys cannot have any other footprint.
-/

@[expose] public section
namespace SSA.HeapTest.Refill

open Ref SSA.Std Nom SepAlg

variable {𝔸 X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X]

def Saturated (P : Fam 𝔸 X (Heap 𝔸)) (a b : 𝔸) : Prop :=
  ∀ u v, ∃ x, (Heap.single a u).set b v ∈ P.sat x

def Barrier (P : Fam 𝔸 X (Heap 𝔸)) : Prop :=
  P.Determinate ∧ ∃ a b, a ≠ b ∧ Saturated P a b

variable {P Q : Fam 𝔸 X (Heap 𝔸)} {a b : 𝔸}

omit [Infinite 𝔸] in
theorem Barrier.mono (p : Barrier P) (i : ∀ x, P.sat x ⊆ Q.sat x) (d : Q.Determinate) :
    Barrier Q := by
  obtain ⟨_, a, b, n, s⟩ := p
  exact ⟨d, a, b, n, fun u v => let ⟨x, h⟩ := s u v; ⟨x, i x h⟩⟩

omit [Infinite 𝔸] in
private theorem extend (h : Heap 𝔸) (l : 𝔸) :
    ∃ f g, Join h f g ∧ l ∈ g.dom := by
  by_cases m : l ∈ h.dom
  · exact ⟨_, _, join_emp _, m⟩
  · exact ⟨_, _, Heap.join_single m (.num 0), by simp⟩

omit [Infinite 𝔸] in
theorem Saturated.keys (s : Saturated P a b) (n : a ≠ b) (d : P.Determinate)
    {x : X} {h : Heap 𝔸} (m : h ∈ P.sat x) : h.dom = {b, a} := by
  obtain ⟨_, g, i, t⟩ := extend h a
  obtain ⟨_, w, j, l⟩ := extend g b
  obtain ⟨f, _, k⟩ := join_assoc i j
  have r : a ∈ (w.erase b).dom := by simp [Heap.join_dom j, t, n]
  obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.mp ((w.hdom b).mp l)
  obtain ⟨u, e'⟩ := Option.ne_none_iff_exists'.mp (((w.erase b).hdom a).mp r)
  obtain ⟨_, p, q⟩ := join_assoc (join_erase_single e') (join_erase_single e)
  have eq := join_func p (Heap.join_single (h := Heap.single a u) (by simp [n.symm]) v)
  rw [eq] at q
  obtain ⟨z, hz⟩ := s u v
  have := (d (join_comm k) q m hz).2
  have := join_cancel k (join_comm (this.symm ▸ q))
  rw [this]
  simp

theorem not_barrier (l : 𝔸)
    (av : ∀ h : Heap 𝔸, l ∉ supp h → ∃ x u, u ∈ P.sat x ∧ ∃ w, Join h u w) :
    ¬ Barrier P := by
  rintro ⟨d, a, b, n, p⟩
  have block (c : 𝔸) (t : c ∈ ({b, a} : Finset 𝔸)) (r : l ≠ c) : False := by
    obtain ⟨x, u, m, _, j⟩ := av (Heap.single c (.num 0)) (by simp [Heap.supp_single, Val.supp_num, r])
    exact Heap.not_mem_right j (mem_dom_single ..) ((p.keys n d m).symm ▸ t)
  by_cases h : l = a
  · exact block b (by simp) (h ▸ n)
  · exact block a (by simp) h

omit [Infinite 𝔸] in
theorem thin {P : Fam 𝔸 X (Heap 𝔸)} (k : ∀ x h, h ∈ P.sat x → h.dom.card ≤ 1) :
    ¬ Barrier P := by
  rintro ⟨_, a, b, n, p⟩
  obtain ⟨x, h⟩ := p (.num 0) (.num 0)
  simpa [n.symm] using k x _ h

end SSA.HeapTest.Refill
