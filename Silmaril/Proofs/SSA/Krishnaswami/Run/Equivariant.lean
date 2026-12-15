module

public import Silmaril.SSA.Krishnaswami.Run.Equivariant.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Equivariant.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

section Avoids

variable {𝔸 : Type*} [DecidableEq 𝔸] {X : Type*} [MulAction (FinPerm 𝔸) X]

omit [DecidableEq 𝔸] in
theorem Avoids.proof_smul {B : Finset 𝔸} {x : X} (h : Avoids B x) (π : FinPerm 𝔸) :
    Avoids (B.map π.toEmbedding) (π • x) := by
  obtain ⟨s, hs, hd⟩ := h
  refine ⟨s.map π.toEmbedding, ?_, (Finset.disjoint_map _).2 hd⟩
  have := hs.smul π
  rwa [Finset.coe_map]

end Avoids

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

variable {M}

theorem StepN.proof_smul (hM : M.Equivariant) {c c' : Tree S.R X} {w w' : W} {B N : Finset 𝔸}
    (h : M.StepN c w B N c' w') (π : FinPerm 𝔸) :
    M.StepN (π • c) (π • w) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • c') (π • w') := by
  obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, hav, hdis, rfl, rfl⟩ := h
  refine ⟨π • a, fun r => π • κ (π⁻¹ • r : S.Ret a.kind), (π • ·) '' O, π • b,
    Tree.smul_node π a κ, ?_, ⟨_, hmem, rfl⟩, ?_, hav.proof_smul π, ?_, ?_, map_supp π (b, w')⟩
  · rw [hM π a w, hstep]
    rfl
  · intro e he
    have h1 := hsub (FinPerm.mem_map.1 he)
    exact (mem_supp_smul (π := π) (x := (b, w'))).2 h1
  · rw [Finset.disjoint_left]
    intro e he he'
    exact Finset.disjoint_left.1 hdis (FinPerm.mem_map.1 he) (mem_supp_smul.1 he')
  · change π • κ b = π • κ (π⁻¹ • π • b)
    rw [inv_smul_smul]

theorem Step.proof_smul (hM : M.Equivariant) {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (h : M.Step c w B c' w') (π : FinPerm 𝔸) :
    M.Step (π • c) (π • w) (B.map π.toEmbedding) (π • c') (π • w') := by
  obtain ⟨N, h⟩ := h.stepN
  exact (h.proof_smul hM π).step

theorem Exits.proof_smul (hM : M.Equivariant) {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.Exits c w B x w') (π : FinPerm 𝔸) :
    M.Exits (π • c) (π • w) (B.map π.toEmbedding) (π • x) (π • w') := by
  induction h with
  | ret x w =>
    rw [Tree.smul_ret, Finset.map_empty]
    exact Exits.ret _ _
  | step hs _ ih =>
    rw [Finset.map_union]
    exact Exits.step (hs.proof_smul hM π) ih

theorem Reaches.proof_smul (hM : M.Equivariant) {c c' : Tree S.R X} {w w' : W}
    (h : M.Reaches c w c' w') (π : FinPerm 𝔸) : M.Reaches (π • c) (π • w) (π • c') (π • w') := by
  induction h with
  | refl c w => exact Reaches.refl _ _
  | step hs _ ih => exact Reaches.step (hs.proof_smul hM π) ih

theorem Faults.proof_smul (hM : M.Equivariant) {c : Tree S.R X} {w : W} (h : M.Faults c w)
    (π : FinPerm 𝔸) : M.Faults (π • c) (π • w) := by
  obtain ⟨c', w', a, κ, hr, rfl, hs⟩ := h
  refine ⟨_, _, π • a, _, hr.proof_smul hM π, Tree.smul_node π a κ, ?_⟩
  rw [hM π a w', hs]
  rfl

theorem Blocked.proof_smul (hM : M.Equivariant) {c : Tree S.R X} {w : W} (h : M.Blocked c w)
    (π : FinPerm 𝔸) : M.Blocked (π • c) (π • w) := by
  obtain ⟨c', w', a, κ, hr, rfl, hs⟩ := h
  refine ⟨_, _, π • a, _, hr.proof_smul hM π, Tree.smul_node π a κ, ?_⟩
  rw [hM π a w', hs]
  simp

theorem Diverges.proof_smul (hM : M.Equivariant) {c : Tree S.R X} {w : W} (h : M.Diverges c w)
    (π : FinPerm 𝔸) : M.Diverges (π • c) (π • w) := by
  obtain ⟨D, hD, hstep⟩ := h
  refine ⟨fun c w => D (π⁻¹ • c) (π⁻¹ • w), by simpa using hD, fun c w hcw => ?_⟩
  rcases hstep _ _ hcw with h0 | ⟨B, c', w', hs, hD'⟩
  · left
    have : c = π • (⊥ : Tree S.R X) := by rw [← h0, smul_inv_smul]
    rw [this, Tree.smul_bot]
  · right
    have := hs.proof_smul hM π
    rw [smul_inv_smul, smul_inv_smul] at this
    exact ⟨B.map π.toEmbedding, π • c', π • w', this, by simpa using hD'⟩

theorem proof_faults_smul_iff (hM : M.Equivariant) {c : Tree S.R X} {w : W} (π : FinPerm 𝔸) :
    M.Faults (π • c) (π • w) ↔ M.Faults c w :=
  ⟨fun h => by simpa using h.proof_smul hM π⁻¹, fun h => h.proof_smul hM π⟩

theorem proof_diverges_smul_iff (hM : M.Equivariant) {c : Tree S.R X} {w : W} (π : FinPerm 𝔸) :
    M.Diverges (π • c) (π • w) ↔ M.Diverges c w :=
  ⟨fun h => by simpa using h.proof_smul hM π⁻¹, fun h => h.proof_smul hM π⟩

theorem proof_out_smul (hM : M.Equivariant) (c : Tree S.R X) (w : W) (π : FinPerm 𝔸) :
    M.out (π • c) (π • w) = (M.out c w).map fun O => Option.map (π • ·) '' O := by
  by_cases hf : M.Faults c w
  · rw [out, out, ite_eq_left hf, ite_eq_left ((proof_faults_smul_iff hM π).2 hf)]
    rfl
  · rw [out, out, ite_eq_right hf, ite_eq_right (mt (proof_faults_smul_iff hM π).1 hf), Option.map_some]
    congr 1
    ext o
    constructor
    · rintro (⟨B, x, w', he, rfl⟩ | ⟨hd, rfl⟩)
      · have he' := he.proof_smul hM π⁻¹
        rw [inv_smul_smul, inv_smul_smul] at he'
        refine ⟨some (Res.mk (B.map π⁻¹.toEmbedding) (π⁻¹ • x, π⁻¹ • w')),
          Or.inl ⟨_, _, _, he', rfl⟩, ?_⟩
        change some (π • (π⁻¹ • Res.mk B (x, w'))) = _
        rw [smul_inv_smul]
      · exact ⟨none, Or.inr ⟨(proof_diverges_smul_iff hM π).1 hd, rfl⟩, rfl⟩
    · rintro ⟨o', (⟨B, x, w', he, rfl⟩ | ⟨hd, rfl⟩), rfl⟩
      · exact Or.inl ⟨_, _, _, he.proof_smul hM π, rfl⟩
      · exact Or.inr ⟨(proof_diverges_smul_iff hM π).2 hd, rfl⟩

end Machine

end SSA
