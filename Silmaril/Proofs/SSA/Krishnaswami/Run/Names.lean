module

public import Silmaril.SSA.Krishnaswami.Run.Names.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Names.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

variable {M}

theorem ExitsAv.proof_mono {D D' : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsAv D c w B x w') (hD : D' ⊆ D) : M.ExitsAv D' c w B x w' := by
  induction h generalizing D' with
  | ret D x w => exact ExitsAv.ret D' x w
  | step hs hd _ ih =>
    exact ExitsAv.step hs (hd.mono_right hD)
      (ih (Finset.union_subset_union_left (Finset.union_subset_union_left hD)))

theorem ExitsAv.proof_disjoint {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsAv D c w B x w') : Disjoint B D := by
  induction h with
  | ret D x w => exact Finset.disjoint_empty_left _
  | step hs hd _ ih =>
    rw [Finset.disjoint_union_left]
    exact ⟨hd, ih.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)⟩

theorem ExitsAv.proof_smul (hM : M.Equivariant) {D : Finset 𝔸} {c : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} {x : X} (h : M.ExitsAv D c w B x w') (π : FinPerm 𝔸) :
    M.ExitsAv (D.map π.toEmbedding) (π • c) (π • w) (B.map π.toEmbedding) (π • x) (π • w') := by
  induction h with
  | ret D x w =>
    rw [Tree.smul_ret, Finset.map_empty]
    exact ExitsAv.ret _ _ _
  | @step D c c' w w' w'' B N B' x hs hd _ ih =>
    rw [Finset.map_union]
    refine ExitsAv.step (hs.smul hM π) ((Finset.disjoint_map _).2 hd) ?_
    have e : D.map π.toEmbedding ∪ supp (π • w) ∪ N.map π.toEmbedding =
        (D ∪ supp w ∪ N).map π.toEmbedding := by
      ext a
      simp only [Finset.mem_union, FinPerm.mem_map, mem_supp_smul]
    rw [e]
    exact ih

theorem Exits.proof_avoiding (hE : M.Equivariant) {c : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} {x : X} (h : M.Exits c w B x w') (D : Finset 𝔸) :
    ∃ B₁ x₁ w₁, M.ExitsAv D c w B₁ x₁ w₁ ∧ Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) := by
  induction h generalizing D with
  | ret x w => exact ⟨∅, x, w, ExitsAv.ret D x w, rfl⟩
  | @step c c' w w' w'' B B' x hs hex ih =>
    obtain ⟨N, hsN⟩ := hs.stepN
    obtain ⟨s, hsup, hBs⟩ := hs.avoids
    -- move the names of the first step to names that are new for all of the run
    obtain ⟨ρ, hρfix, hρD⟩ := exists_fresh_swap B (D ∪ s ∪ supp w ∪ supp (x, w''))
    have hfix' : ∀ a, a ∉ B → a ∈ D ∪ s ∪ supp w ∪ supp (x, w'') → ρ a = a :=
      fun a h1 h2 => hρfix a h1 fun h3 => Finset.disjoint_left.1 hρD h3 h2
    have hρc : ρ • c = c := hsup ρ fun a ha =>
      hfix' a (fun hb => Finset.disjoint_left.1 hBs hb (Finset.mem_coe.1 ha))
        (by simp [Finset.mem_coe.1 ha])
    have hρw : ρ • w = w := smul_eq_of_fixes_supp fun a ha =>
      hfix' a (fun hb => Finset.disjoint_left.1 hs.disjoint hb ha) (by simp [ha])
    have hs' := hsN.smul hE ρ
    rw [hρc, hρw] at hs'
    -- the rest of the run, with names off everything so far, carried along `ρ`
    obtain ⟨B₂, x₂, w₂, hav, heq⟩ :=
      ih ((D ∪ supp w ∪ N.map ρ.toEmbedding).map ρ⁻¹.toEmbedding)
    have hav' := hav.proof_smul hE ρ
    rw [FinPerm.map_inv_map] at hav'
    refine ⟨_, _, _, ExitsAv.step hs' (hρD.mono_right fun a ha => by
      simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl ha))) hav', ?_⟩
    -- the outcome is fixed by `ρ`
    have hfix : ρ • Res.mk (B ∪ B') (x, w'') = Res.mk (B ∪ B') (x, w'') :=
      smul_eq_of_fixes_supp fun a ha => by
        rw [Res.supp_mk, Finset.mem_sdiff, Finset.mem_union, not_or] at ha
        exact hfix' a ha.2.1 (Finset.mem_union_right _ ha.1)
    rw [← hfix, Res.smul_mk, Finset.map_union, ← Res.nu_mk, ← Res.nu_mk]
    congr 1
    have := congrArg (ρ • ·) heq
    exact this

end Machine

end SSA
