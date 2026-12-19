module

public import Silmaril.SSA.FeedbackMeet.Limits.Defs

/-! # Why framing and observable cuts preserve pairs

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Limits.Proofs

open Ref BaseRuleRepair RecordSaturation
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}
open Nom SepAlg
variable {γ : I.env Γ}
variable {K : LTyR I Γ j} {U T M V B D : LTyR I Γ k}
    {r : RTm I Γ (.prod j k) (.lab k)} {c d : Parts I k}

private theorem color {x : I.lab k} {a b u v w : W}
    (h : BaseRecordEquality.Covered U T) (h₁ : a ∈ (U.meet T).at γ x) (h₂ : b ∈ (U.meet T).at γ x)
    (j₁ : Join a u w) (j₂ : Join b v w) :
    (a ∈ U.at γ x ∧ b ∈ U.at γ x) ∨ (a ∈ T.at γ x ∧ b ∈ T.at γ x) := by
  induction U with
  | top => exact x.elim
  | prod _ _ l r =>
    cases T
    cases x with
    | inl x => exact l h.1 h₁ h₂
    | inr x => exact r h.2 h₁ h₂
  | arr =>
    cases T
    obtain ⟨_, _, l, r, covers, no⟩ := h
    rcases covers (γ, x) h₁ with p | p <;> rcases covers (γ, x) h₂ with q | q
    · exact .inl ⟨l _ p, l _ q⟩
    · exact (no _ _ _ _ _ _ p q (join_comm j₁) (join_comm j₂)).elim
    · exact (no _ _ _ _ _ _ q p (join_comm j₂) (join_comm j₁)).elim
    · exact .inr ⟨r _ p, r _ q⟩

theorem cover {f g w : W} (j₁ : Join c.p f w) (j₂ : Join c.q g w)
    (h : BaseRecordEquality.Covered U T) (p : c.accepts γ (U.meet T)) :
    c.accepts γ U ∨ c.accepts γ T := by
  unfold Parts.accepts at p ⊢
  simp only [close, LTyR.at_star] at p ⊢
  obtain ⟨⟨a, u, ha, hu, i₁⟩, ⟨b, v, hb, hv, i₂⟩⟩ := p
  obtain ⟨_, _, k₁⟩ := join_assoc i₁ j₁
  obtain ⟨_, _, k₂⟩ := join_assoc i₂ j₂
  rcases color h ha hb k₁ k₂ with ⟨l, r⟩ | ⟨l, r⟩
  · exact .inl ⟨⟨a, u, l, hu, i₁⟩, ⟨b, v, r, hv, i₂⟩⟩
  · exact .inr ⟨⟨a, u, l, hu, i₁⟩, ⟨b, v, r, hv, i₂⟩⟩

theorem frame (h : Inside D (close U)) (p : c.accepts γ D) : c.accepts γ U := by
  have f : Inside (close D) (close U) := by
    intro δ x w hw
    rw [LTyR.at_star] at hw
    obtain ⟨a, _, ha, _, j⟩ := hw
    exact upward U δ x _ _ _ (h δ x ha) j
  exact ⟨f _ _ p.1, f _ _ p.2⟩

end SSA.FeedbackMeet.Limits.Proofs
