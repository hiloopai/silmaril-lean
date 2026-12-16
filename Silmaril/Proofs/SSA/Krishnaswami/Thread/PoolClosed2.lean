module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed2.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed2.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {σ σ' : St 𝔸 S X} {w w' : W}
  {B : Finset 𝔸}

theorem PoolStep.proof_disjoint_st (h : PoolStep M σ w B σ' w') : Disjoint B (supp σ) := by
  cases h with
  | base _ _ hd => exact hd
  | fork _ ha _ => exact Finset.disjoint_singleton_left.2 ha
  | newlock _ hl _ => exact Finset.disjoint_singleton_left.2 hl
  | join _ _ => exact Finset.disjoint_empty_left _
  | detach _ _ => exact Finset.disjoint_empty_left _
  | acquire _ _ => exact Finset.disjoint_empty_left _
  | release _ _ => exact Finset.disjoint_empty_left _
  | destroy _ _ => exact Finset.disjoint_empty_left _

theorem PoolStep.proof_disjoint_w (h : PoolStep M σ w B σ' w') : Disjoint B (supp w) := by
  cases h with
  | base _ hact _ =>
    obtain ⟨_, _, _, _, hd⟩ := hact
    exact hd
  | fork _ _ ha => exact Finset.disjoint_singleton_left.2 ha
  | newlock _ _ hl => exact Finset.disjoint_singleton_left.2 hl
  | join _ _ => exact Finset.disjoint_empty_left _
  | detach _ _ => exact Finset.disjoint_empty_left _
  | acquire _ _ => exact Finset.disjoint_empty_left _
  | release _ _ => exact Finset.disjoint_empty_left _
  | destroy _ _ => exact Finset.disjoint_empty_left _

theorem PoolStep.proof_smul (hE : M.Equivariant) (h : PoolStep M σ w B σ' w') (π : FinPerm 𝔸) :
    PoolStep M (π • σ) (π • w) (B.map π.toEmbedding) (π • σ') (π • w') := by
  have hex := h.exits_body.smul (withSched_equivariant hE) π
  rw [smul_body] at hex
  refine body_exits_inr hex (Finset.disjoint_left.2 fun a ha hs => ?_)
  rw [FinPerm.mem_map] at ha
  rw [mem_supp_smul] at hs
  exact Finset.disjoint_left.1 h.proof_disjoint_st ha hs

theorem PoolExits.proof_exitsN {x : X} (h : PoolExits M σ w B x w') :
    ∃ n, PoolExitsN M n σ w B x w' := by
  induction h with
  | done hx => exact ⟨0, .done hx⟩
  | step hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step hs hn⟩

theorem PoolExitsN.proof_smul (hE : M.Equivariant) {n : ℕ} {x : X}
    (h : PoolExitsN M n σ w B x w') (π : FinPerm 𝔸) :
    PoolExitsN M n (π • σ) (π • w) (B.map π.toEmbedding) (π • x) (π • w') := by
  induction h with
  | done hx =>
    rw [Finset.map_empty]
    exact .done (St.done_smul.2 hx)
  | step hs _ ih =>
    rw [Finset.map_union]
    exact .step (hs.proof_smul hE π) ih

theorem PoolExits.proof_chain (hE : M.Equivariant) {α : Type*} (R : St 𝔸 S X → W → α → Prop)
    (F : α → Finset 𝔸) (T : α → Finset 𝔸 → α → Prop)
    (hstep : ∀ (σ : St 𝔸 S X) (w : W) (a : α) (B : Finset 𝔸) (σ' : St 𝔸 S X) (w' : W),
      R σ w a → PoolStep M σ w B σ' w' → Disjoint B (F a) → ∃ a', T a B a' ∧ R σ' w' a')
    {x : X} {a : α} (h : PoolExits M σ w B x w') (hR : R σ w a) :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (w₁ : W) (σ₁ : St 𝔸 S X) (a₁ : α),
      Chain T a B₁ a₁ ∧ R σ₁ w₁ a₁ ∧ σ₁.Done x₁ ∧ Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) := by
  obtain ⟨n, hn⟩ := h.proof_exitsN
  clear h
  induction n generalizing σ w B x w' a with
  | zero =>
    cases hn with
    | done hx => exact ⟨∅, x, w, σ, a, Chain.refl a, hR, hx, rfl⟩
  | succ n ih =>
    cases hn with
    | @step _ _ σ' _ w₀ _ B B' _ hs htl =>
      -- move the names of the first step to names that `T` does not know and that are new for
      -- all of the run
      obtain ⟨ρ, hρfix, hρD⟩ := exists_fresh_swap B (F a ∪ supp σ ∪ supp w ∪ supp (x, w'))
      have hfix' : ∀ b, b ∉ B → b ∈ F a ∪ supp σ ∪ supp w ∪ supp (x, w') → ρ b = b :=
        fun b h1 h2 => hρfix b h1 fun h3 => Finset.disjoint_left.1 hρD h3 h2
      have hρσ : ρ • σ = σ := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.proof_disjoint_st hB hb) (by simp [hb])
      have hρw : ρ • w = w := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.proof_disjoint_w hB hb) (by simp [hb])
      have hs' := hs.proof_smul hE ρ
      rw [hρσ, hρw] at hs'
      obtain ⟨a', hT, hR'⟩ := hstep σ w a _ _ _ hR hs' (hρD.mono_right fun b hb => by
        simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hb)))
      -- the rest of the run, carried along `ρ`
      obtain ⟨B₂, x₂, w₂, σ₂, a₂, hch, hR₂, hdone, heq⟩ := ih hR' (htl.proof_smul hE ρ)
      refine ⟨_, x₂, w₂, σ₂, a₂, Chain.step hT hch, hR₂, hdone, ?_⟩
      -- the outcome is fixed by `ρ`
      have hfix : ρ • Res.mk (B ∪ B') (x, w') = Res.mk (B ∪ B') (x, w') :=
        smul_eq_of_fixes_supp fun b hb => by
          rw [Res.supp_mk, Finset.mem_sdiff, Finset.mem_union, not_or] at hb
          exact hfix' b hb.2.1 (Finset.mem_union_right _ hb.1)
      rw [← hfix, Res.smul_mk, Finset.map_union, ← Res.nu_mk, ← Res.nu_mk]
      exact congrArg (Res.nu (B.map ρ.toEmbedding)) heq

theorem proof_diverges_run_step (hE : M.Equivariant) (h : M.withSched.Diverges (run σ) w)
    (F : Finset 𝔸) :
    (∃ i, σ.tree i = some ⊥) ∨
      ∃ (B : Finset 𝔸) (σ' : St 𝔸 S X) (w' : W), PoolStep M σ w B σ' w' ∧ Disjoint B F ∧
        M.withSched.Diverges (run σ') w' := by
  rw [run_eq] at h
  rcases Diverges.of_bind (withSched_equivariant hE) (body_fs.apply σ) h (supp σ ∪ F) with
    h1 | ⟨B, z, w', hex, hB, hdiv⟩
  · exact Or.inl (body_diverges_iff.1 h1)
  · cases z with
    | inl y => exact (M.withSched.not_diverges_ret hdiv).elim
    | inr σ' =>
      exact Or.inr ⟨B, σ', w', body_exits_inr hex (hB.mono_right Finset.subset_union_left),
        hB.mono_right Finset.subset_union_right, hdiv⟩

end Machine

end SSA
