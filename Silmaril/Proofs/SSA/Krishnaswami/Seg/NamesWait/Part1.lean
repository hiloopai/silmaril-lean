module

public import Silmaril.SSA.Krishnaswami.Seg.NamesWait.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesWait.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]

variable {E : NEnv 𝔸 P L}

theorem NMoves.proof_trans {m m' : Mark} {p p₁ p₂ : P} {N N' : Finset 𝔸} (h : NMoves E m p N p₁)
    (h' : NMoves E m' p₁ N' p₂) : NMoves E (m * m') p (N ∪ N') p₂ := by
  induction h with
  | refl => rwa [one_mul, Finset.empty_union]
  | head hm _ ih =>
    rw [mul_assoc, Finset.union_assoc]
    exact NMoves.head hm (ih h')

theorem NMoves.proof_smul {m : Mark} {p p' : P} {N : Finset 𝔸} (h : NMoves E m p N p')
    {π : FinPerm 𝔸} (hπ : ∀ a ∈ E.G, π a = a) :
    NMoves E m (π • p) (N.map π.toEmbedding) (π • p') := by
  induction h with
  | refl => exact NMoves.refl _
  | head hm _ ih =>
    rw [Finset.map_union]
    exact NMoves.head (E.move_eqv π hπ _ _ _ _ hm) ih

theorem NMoves.proof_fresh {m : Mark} {p p' : P} {N : Finset 𝔸} (h : NMoves E m p N p') :
    Disjoint N E.G := by
  induction h with
  | refl => exact Finset.disjoint_empty_left _
  | head hm _ ih =>
    exact Finset.disjoint_union_left.2
      ⟨Finset.disjoint_of_subset_right Finset.subset_union_left (E.fresh _ _ _ _ hm), ih⟩

theorem NMoves.proof_made {m : Mark} {p p' : P} {N : Finset 𝔸} (h : NMoves E m p N p') :
    supp p' ⊆ E.G ∪ (supp p ∪ N) := by
  induction h with
  | refl => exact Finset.subset_union_left.trans Finset.subset_union_right
  | head hm _ ih =>
    intro a ha
    have h1 := ih ha
    have h2 : a ∈ supp _ → a ∈ E.G ∪ (supp _ ∪ _) := fun h => E.made _ _ _ _ hm h
    simp only [Finset.mem_union] at h1 h2 ⊢
    tauto

theorem NMInf.proof_unfold {p : P} (h : NMInf E p) :
    ∃ m N p', NMoves E m p N p' ∧ m.marked = true ∧ NMInf E p' := by
  obtain ⟨I, hI, hstep⟩ := h
  obtain ⟨m, N, p', hr, hm, hI'⟩ := hstep p hI
  exact ⟨m, N, p', hr, hm, I, hI', hstep⟩

theorem NMInf.proof_of_moves {m : Mark} {p p₁ : P} {N : Finset 𝔸} (hr : NMoves E m p N p₁)
    (h : NMInf E p₁) : NMInf E p := by
  refine ⟨fun v => (∃ m N, NMoves E m v N p₁) ∨ NMInf E v, Or.inl ⟨m, N, hr⟩, ?_⟩
  rintro v (⟨m', N', hv⟩ | hv)
  · obtain ⟨m₂, N₂, p₂, h1, h2, h3⟩ := h.proof_unfold
    exact ⟨m' * m₂, _, p₂, hv.proof_trans h1, by simp [h2], Or.inr h3⟩
  · obtain ⟨m₂, N₂, p₂, h1, h2, h3⟩ := hv.proof_unfold
    exact ⟨m₂, N₂, p₂, h1, h2, Or.inr h3⟩

theorem NMInf.proof_smul {p : P} (h : NMInf E p) {π : FinPerm 𝔸} (hπ : ∀ a ∈ E.G, π a = a) :
    NMInf E (π • p) := by
  refine ⟨fun v => ∃ p, v = π • p ∧ NMInf E p, ⟨p, rfl, h⟩, ?_⟩
  rintro _ ⟨p, rfl, hp⟩
  obtain ⟨m, N, p', h1, h2, h3⟩ := hp.proof_unfold
  exact ⟨m, _, π • p', h1.proof_smul hπ, h2, p', rfl, h3⟩

variable (E)

theorem proof_nsupp_waitN : NSupp E.G fun (_ : Pt.{0}) p => (waitN E p : NObs 𝔸 P L Pt.{u}) where
  ex π hπ _ p m o ho := by
    obtain ⟨N, p', h, rfl⟩ := ho
    exact ⟨N.map π.toEmbedding, π • p', h.proof_smul hπ, rfl⟩
  dead π hπ _ p d hd := by
    obtain ⟨m, N, p', h, rfl⟩ := hd
    refine ⟨m, N.map π.toEmbedding, π • p', h.proof_smul hπ, ?_⟩
    rw [E.cov_eqv]
    rfl
  inf π hπ _ p hi := NMInf.proof_smul hi hπ
  supp_ex x p m o ho := by
    obtain ⟨N, p', h, rfl⟩ := ho
    rw [Res.supp_mk, supp_prod, supp_pt, Finset.empty_union]
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
    have h3 := h.proof_made h1
    simp only [Finset.mem_union] at h3 ⊢
    tauto
  supp_dead x p d hd := by
    obtain ⟨m, N, p', h, rfl⟩ := hd
    rw [Res.supp_mk]
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
    have h3 := h.proof_made (supp_map_subset E.cov E.cov_eqv p' h1)
    simp only [Finset.mem_union] at h3 ⊢
    tauto

end SSA.Seg
