module

public import Silmaril.SSA.Krishnaswami.Thread.PsiRo.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiRoEnd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Z : Type u} [Nominal 𝔸 Z]

theorem SegEnd.proof_exits_alone (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {D D' : Finset 𝔸}
    {c : Tree S.R Z} {z : Z} {h h' : W} (hs : Supports (↑D : Set 𝔸) c) (hnf : ¬ M.Faults c h)
    (hx : M.SegEnd D c h D' z h') : ∃ B, M.Exits c h B z h' := by
  induction hx with
  | ret D z h => exact ⟨_, Exits.ret z h⟩
  | @step D D' k v κ h g w w' h₁ h'' B b z hw ha hd hw' _ ih =>
    obtain ⟨O, hO, hmem, hsub, hdw⟩ := ha
    have hstep : M.Step (Tree.node (R := S.R) ⟨k, v⟩ κ) w B (κ b) w' :=
      ⟨⟨k, v⟩, κ, O, b, rfl, hO, hmem, hsub, ⟨D, hs, hd⟩, hdw, rfl⟩
    have halone : M.Step (Tree.node (R := S.R) ⟨k, v⟩ κ) h B (κ b) h₁ :=
      (persInv_acts hW (𝒜 := fun _ : S.Act => True) (X := Z) fun a _ => hP a).step_alone
        ⟨acts_true _, hnf⟩ hw hstep hw'
    have hs' : Supports (↑(D ∪ supp w ∪ supp (b, w')) : Set 𝔸) (κ b) := by
      refine Tree.supports_sub_of_supports hs
        (Finset.subset_union_left.trans Finset.subset_union_left) ?_
      refine supports_mono ?_ (supp_supports b)
      rw [supp_prod]
      exact Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_right)
    obtain ⟨B', hrest⟩ := ih hs' fun hf => hnf (Halts.step halone hf)
    exact ⟨_, Exits.step halone hrest⟩

theorem proof_psiRo_end (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D D' : Finset 𝔸} {c : Tree S.R Z} {h h' : W} {z : Z}
    (hΨ : M.psiRo Z D c h) (hc : Supports (↑D : Set 𝔸) c)
    (hx : M.SegEnd D c h D' z h') : h' = h := by
  obtain ⟨hnf, hag⟩ := hΨ emp h (join_emp h)
  obtain ⟨B, hex⟩ := hx.proof_exits_alone hW hP hc hnf
  rcases hag with h0 | ⟨x, h1⟩
  · exact (h0.not_exits hE hex).elim
  · exact (h1.exits_ret hE hex).2

theorem proof_psiRo_end_unique (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D D₁ D₂ : Finset 𝔸} {c : Tree S.R Z} {h h₁ h₂ : W} {z₁ z₂ : Z}
    (hΨ : M.psiRo Z D c h) (hc : Supports (↑D : Set 𝔸) c)
    (hx₁ : M.SegEnd D c h D₁ z₁ h₁) (hx₂ : M.SegEnd D c h D₂ z₂ h₂) : z₁ = z₂ ∧ h₁ = h₂ := by
  obtain ⟨hnf, hag⟩ := hΨ emp h (join_emp h)
  obtain ⟨B₁, hex₁⟩ := hx₁.proof_exits_alone hW hP hc hnf
  obtain ⟨B₂, hex₂⟩ := hx₂.proof_exits_alone hW hP hc hnf
  rcases hag with h0 | ⟨x, h1⟩
  · exact (h0.not_exits hE hex₁).elim
  · obtain ⟨rfl, rfl⟩ := h1.exits_ret hE hex₁
    obtain ⟨rfl, rfl⟩ := h1.exits_ret hE hex₂
    exact ⟨rfl, rfl⟩

end Machine

end SSA
