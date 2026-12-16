module

public import Silmaril.SSA.Krishnaswami.Seg.SegEnv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegEnv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u a

namespace SSA

open Nom SepAlg

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]

namespace Env

variable (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem proof_posMove_eqv (hN : E.Named G) (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a)
    (p : W × E.FsQ) (N : Finset 𝔸) (b : Bool) (p' : W × E.FsQ) (hm : posMove E G p N b p') :
    posMove E G (π • p) (N.map π.toEmbedding) b (π • p') := by
  obtain ⟨h1, h2, ⟨w, hw⟩, h4⟩ := hm
  refine ⟨congrArg (π • ·) h1, hN.move π hπ _ _ _ _ h2, ⟨π • w, ?_⟩, ?_⟩
  · have h5 := NomSepAlg.join_smul π hw
    rwa [← hN.frame π hπ] at h5
  · refine Finset.disjoint_left.2 fun a ha hs => ?_
    rw [FinPerm.mem_map] at ha
    rcases Finset.mem_union.1 hs with h | h
    · rw [Seg.inv_fixes hπ a h] at ha
      exact Finset.disjoint_left.1 h4 ha (Finset.mem_union_left _ h)
    · exact Finset.disjoint_left.1 h4 ha (Finset.mem_union_right _ (supp_smul_subset h))

theorem proof_posMove_made (hN : E.Named G) (p : W × E.FsQ) (N : Finset 𝔸) (b : Bool)
    (p' : W × E.FsQ) (hm : posMove E G p N b p') : supp p' ⊆ G ∪ (supp p ∪ N) := by
  obtain ⟨h, q⟩ := p
  obtain ⟨h', q'⟩ := p'
  obtain ⟨h1, h2, -, -⟩ := hm
  obtain rfl : h' = h := h1
  rw [supp_prod, supp_prod]
  have hq : Supports (↑(G ∪ supp q) : Set 𝔸) q.1 := fun π hπ =>
    q.supports π fun a ha =>
      hπ a (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 ha)))
  have h3 := FsQ.supp_subset
    (hN.made (G ∪ supp q) q.1 N b q'.1 Finset.subset_union_left hq h2)
  intro a ha
  have h5 : a ∈ supp q' → a ∈ G ∪ supp q ∪ N := fun h => h3 h
  simp only [Finset.mem_union] at ha h5 ⊢
  tauto

end Env

end SSA
