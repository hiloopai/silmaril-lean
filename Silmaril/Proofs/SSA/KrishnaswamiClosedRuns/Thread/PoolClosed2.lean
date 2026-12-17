module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed2.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolClosed2.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-closed-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {σ σ' : St 𝔸 S X} {w w' : W}
  {B : Finset 𝔸}

theorem PoolReaches.proof_reachN {P : St 𝔸 S X → W → Prop} {σ₁ : St 𝔸 S X} {w₁ : W}
    (h : PoolReaches M σ w σ₁ w₁) (hP : P σ₁ w₁) : ∃ n, PoolReachN M P n σ w := by
  induction h with
  | refl σ w => exact ⟨0, .here hP⟩
  | step hst _ ih =>
    obtain ⟨n, hn⟩ := ih hP
    exact ⟨n + 1, .step hst hn⟩

theorem PoolReachN.proof_smul (hE : M.Equivariant) {P : St 𝔸 S X → W → Prop}
    (hP : ∀ (σ : St 𝔸 S X) (w : W) (π : FinPerm 𝔸), P σ w → P (π • σ) (π • w)) {n : ℕ}
    (h : PoolReachN M P n σ w) (π : FinPerm 𝔸) : PoolReachN M P n (π • σ) (π • w) := by
  induction h with
  | here hs => exact .here (hP _ _ π hs)
  | step hs _ ih => exact .step (hs.smul hE π) ih

theorem PoolReaches.proof_chain (hE : M.Equivariant) {P : St 𝔸 S X → W → Prop}
    (hP : ∀ (σ : St 𝔸 S X) (w : W) (π : FinPerm 𝔸), P σ w → P (π • σ) (π • w)) {α : Type*}
    (R : St 𝔸 S X → W → α → Prop) (F : α → Finset 𝔸) (T : α → Finset 𝔸 → α → Prop)
    (hstep : ∀ (σ : St 𝔸 S X) (w : W) (a : α) (B : Finset 𝔸) (σ' : St 𝔸 S X) (w' : W),
      R σ w a → PoolStep M σ w B σ' w' → Disjoint B (F a) → ∃ a', T a B a' ∧ R σ' w' a')
    {a : α} {σ₁ : St 𝔸 S X} {w₁ : W} (h : PoolReaches M σ w σ₁ w₁) (hP₁ : P σ₁ w₁)
    (hR : R σ w a) :
    ∃ (B₂ : Finset 𝔸) (σ₂ : St 𝔸 S X) (w₂ : W) (a₂ : α),
      Chain T a B₂ a₂ ∧ R σ₂ w₂ a₂ ∧ P σ₂ w₂ := by
  obtain ⟨n, hn⟩ := h.proof_reachN hP₁
  clear h hP₁
  induction n generalizing σ w a with
  | zero =>
    cases hn with
    | here hs => exact ⟨∅, σ, w, a, Chain.refl a, hR, hs⟩
  | succ n ih =>
    cases hn with
    | @step _ _ σ' _ w₀ B hs htl =>
      obtain ⟨ρ, hρfix, hρD⟩ := exists_fresh_swap B (F a ∪ supp σ ∪ supp w)
      have hfix' : ∀ b, b ∉ B → b ∈ F a ∪ supp σ ∪ supp w → ρ b = b :=
        fun b h1 h2 => hρfix b h1 fun h3 => Finset.disjoint_left.1 hρD h3 h2
      have hρσ : ρ • σ = σ := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_st hB hb) (by simp [hb])
      have hρw : ρ • w = w := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_w hB hb) (by simp [hb])
      have hs' := hs.smul hE ρ
      rw [hρσ, hρw] at hs'
      obtain ⟨a', hT, hR'⟩ := hstep σ w a _ _ _ hR hs' (hρD.mono_right fun b hb => by
        simp only [Finset.mem_union]; exact Or.inl (Or.inl hb))
      obtain ⟨B₂, σ₂, w₂, a₂, hch, hR₂, hst⟩ := ih hR' (htl.proof_smul hE hP ρ)
      exact ⟨_, σ₂, w₂, a₂, Chain.step hT hch, hR₂, hst⟩

end Machine

end SSA
