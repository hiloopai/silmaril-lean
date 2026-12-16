module

public import Silmaril.SSA.RecordBasis.Defs

public section

namespace SSA.RecordBasis.Proofs

open Ref Nom SepAlg SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

theorem basis_antichain (P : Assn (model N) Γ) : Antichain (basis P) := by
  intro γ p f w hp hw j
  by_contra h
  exact hw.2 ⟨p, f, hp.1, ⟨trivial, h⟩, j⟩

omit [Infinite N] in
private theorem smaller {p f w : Heap N} (j : Join p f w) (h : f ≠ emp) :
    p.dom.card < w.dom.card := by
  have pos : 0 < f.dom.card := by
    apply Finset.card_pos.mpr
    by_contra! hn
    apply h
    have eq : f.val = (emp : Heap N).val := by
      funext x
      by_contra ne
      have hi := (f.hdom x).mpr ne
      rw [hn] at hi
      simp at hi
    cases f
    cases hn
    cases eq
    rfl
  rw [Heap.join_dom j, Finset.card_union_of_disjoint j.1]
  exact Nat.lt_add_of_pos_right pos

theorem basis_covers (P : Assn (model N) Γ) : P.Entails ((basis P).star .top) := by
  intro γ w hw
  induction w using (measure fun v : Heap N => v.dom.card).wf.induction with
  | h w ih =>
    by_cases sub : w ∈ (P.star (diff .top .emp)).sat γ
    · obtain ⟨p, f, hp, ⟨_, hf⟩, j⟩ := sub
      obtain ⟨q, g, hq, _, k⟩ := ih p (smaller j hf) hp
      obtain ⟨r, _, l⟩ := join_assoc k j
      exact ⟨q, r, hq, trivial, l⟩
    · exact ⟨w, emp, ⟨hw, sub⟩, trivial, join_emp w⟩

end SSA.RecordBasis.Proofs
