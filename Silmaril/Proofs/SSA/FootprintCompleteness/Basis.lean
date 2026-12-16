module

public import Silmaril.SSA.FootprintCompleteness.Defs

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std HeapTypicality VectorTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

omit [Infinite N] in
private theorem equal_of_card {h g w : Heap N} (j : Join h g w) (le : w.dom.card ≤ h.dom.card) :
    h = w := by
  obtain ⟨hd, ej⟩ := Heap.join_iff.mp j
  rw [ej] at le
  change (h.dom ∪ g.dom).card ≤ h.dom.card at le
  rw [Finset.card_union_of_disjoint hd] at le
  have empty : g.dom = ∅ := Finset.card_eq_zero.mp (by omega)
  have hg : g = emp := by
    apply Heap.ext_val
    funext a
    exact not_not.mp (mt (g.hdom a).mpr (by simp [empty]))
  rw [hg] at j
  exact join_func (join_emp h) j

/-- Finite heaps always contain a minimal admissible subheap. -/
theorem Proofs.minimal_exists {P : Assn (model N) Γ} {γ : (model N).env Γ} {w : Heap N}
    (hw : w ∈ P.sat γ) : ∃ h g, MinimalInput P γ h ∧ Join h g w := by
  classical
  have hex : ∃ n, ∃ h g, h ∈ P.sat γ ∧ Join h g w ∧ h.dom.card = n :=
    ⟨_, w, emp, hw, join_emp w, rfl⟩
  obtain ⟨h, g, hh, hj, hn⟩ := Nat.find_spec hex
  refine ⟨h, g, ⟨hh, fun v f hv hp => equal_of_card hv ?_⟩, hj⟩
  obtain ⟨k, _, hk⟩ := join_assoc hv hj
  rw [hn]
  exact Nat.find_min' hex ⟨v, k, hp, hk, rfl⟩

/-- Sharp criterion. The uniform bound is needed only on minimal
admissible inputs, even for a precondition that is not upward closed. -/
theorem Proofs.based_iff_minimal (k : ℕ) (P : Assn (model N) Γ) :
    Based k P ↔ ∀ γ w, MinimalInput P γ w → w.dom.card ≤ k := by
  constructor
  · intro h γ w hw
    obtain ⟨p, g, ⟨hp, hk⟩, _, hj⟩ := h γ hw.1
    rwa [hw.2 p g hj hp] at hk
  · intro h γ w hw
    obtain ⟨p, g, hp, hj⟩ := Proofs.minimal_exists hw
    exact ⟨p, g, ⟨hp.1, h γ p hp⟩, trivial, hj⟩

/-- The upward closure of a named assertion always has a bounded basis. -/
theorem Proofs.based_star_top {C : Assn (model N) Γ} (hc : Named C) :
    ∃ k, Based k (C.star .top) := by
  obtain ⟨k, hk⟩ := named_iff_bounded.mp hc
  refine ⟨k, ?_⟩
  rintro γ w ⟨p, g, hp, _, hj⟩
  exact ⟨p, g, ⟨⟨p, emp, hp, trivial, join_emp p⟩, hk γ p hp⟩, trivial, hj⟩

end SSA.FootprintCompleteness
