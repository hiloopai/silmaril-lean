module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Syntax
public import Silmaril.SSA.Krishnaswami.Lab.SubstLemmas.Thms

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

/-- Transport the port's algebra of substitutions to pure refined
terms by recovering their real syntax. -/
theorem real {t : RTm I Γ l p} (h : Pure t) : ∃ u, realize I u = t := by
  induction t with
  | stoup => exact ⟨.stoup, rfl⟩
  | top => exact ⟨.top, rfl⟩
  | fst _ ih => obtain ⟨u, rfl⟩ := ih h; exact ⟨.fst u, rfl⟩
  | snd _ ih => obtain ⟨u, rfl⟩ := ih h; exact ⟨.snd u, rfl⟩
  | lam _ ih => obtain ⟨u, rfl⟩ := ih h; exact ⟨.lam u, rfl⟩
  | app _ v ih => obtain ⟨u, rfl⟩ := ih h; exact ⟨.app u v, rfl⟩
  | let_ v _ ih => obtain ⟨u, rfl⟩ := ih h; exact ⟨.let_ v u, rfl⟩
  | letpair v _ ih => obtain ⟨u, rfl⟩ := ih h; exact ⟨.letpair v u, rfl⟩
  | pair _ _ a b =>
    obtain ⟨u, rfl⟩ := a h.1; obtain ⟨v, rfl⟩ := b h.2
    exact ⟨.pair u v, rfl⟩
  | fix _ _ a b =>
    obtain ⟨u, rfl⟩ := a h.1; obtain ⟨v, rfl⟩ := b h.2
    exact ⟨.fix u v, rfl⟩
  | case x _ _ a b =>
    obtain ⟨u, rfl⟩ := a h.1; obtain ⟨v, rfl⟩ := b h.2
    exact ⟨.case x u v, rfl⟩
  | slet _ _ a b =>
    obtain ⟨u, rfl⟩ := a h.1; obtain ⟨v, rfl⟩ := b h.2
    exact ⟨.slet u v, rfl⟩
  | abort v => exact ⟨.abort v, rfl⟩
  | op | inhale | exhale | observe | new | par => exact False.elim h

private theorem ren (t : LTm S Γ l p) (ρ : Ren Γ Δ) : (realize I t).ren ρ = realize I (t.ren ρ) := by
  induction t generalizing Δ <;> simp only [realize, RTm.ren, LTm.ren, *]

private theorem sub (t : LTm S Γ l p) (σ : Subst Γ Δ) : (realize I t).subst σ = realize I (t.subst σ) := by
  induction t generalizing Δ <;> simp only [realize, RTm.subst, LTm.subst, *]

variable {t : RTm I Γ l p} (h : Pure t)

include h

theorem wk_lift (ρ : Ren Γ Δ) : (t.wk (A := A)).ren ρ.lift = (t.ren ρ).wk := by
  obtain ⟨u, rfl⟩ := real h
  simp only [RTm.wk, ren]
  exact congrArg _ (u.wk_ren_lift ρ)

theorem subst_wk (v : Tm S .pure Γ A) : t.wk.subst₁ v = t := by
  obtain ⟨u, rfl⟩ := real h
  simp only [RTm.wk, RTm.subst₁, ren, sub]
  exact congrArg _ (u.subst₁_wk v)

theorem substTop_wk (v : Tm S .pure (B :: Γ) A) : t.wk.substTop v = t.wk := by
  obtain ⟨u, rfl⟩ := real h
  simp only [RTm.wk, RTm.substTop, ren, sub]
  exact congrArg _ (u.substTop_wk v)

theorem pair_wk : t.wk.subst (Subst.pair (A := A) (B := B)) = t.wk.wk := by
  obtain ⟨u, rfl⟩ := real h
  simp only [RTm.wk, ren, sub]
  exact congrArg _ u.subst_pair_wk

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
