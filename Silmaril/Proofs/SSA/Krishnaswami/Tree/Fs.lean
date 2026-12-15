module

public import Silmaril.SSA.Krishnaswami.Tree.Fs.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Fs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

section Fs

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X : Type u} [MulAction (FinPerm 𝔸) X]

theorem Tree.proof_smul_fs (π : FinPerm 𝔸) (t : Tree S.R X) :
    π • Tree.fs 𝔸 t = Tree.fs 𝔸 (π • t) := by
  refine Subtype.ext ?_
  rw [FsTree.smul_val]
  by_cases h : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) t
  · obtain ⟨s, hs⟩ := h
    have hs' : Supports (↑(s.map π.toEmbedding) : Set 𝔸) (π • t) := by
      rw [Finset.coe_map]
      exact hs.smul π
    rw [Tree.fs_val hs, Tree.fs_val hs']
  · have h' : ¬ ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (π • t) := by
      rintro ⟨s, hs⟩
      refine h ⟨s.map π⁻¹.toEmbedding, ?_⟩
      rw [Finset.coe_map]
      have := hs.smul π⁻¹
      rwa [inv_smul_smul] at this
    rw [Tree.fs_val_of_not h, Tree.fs_val_of_not h']
    exact Tree.smul_bot π

end Fs

end SSA
