module

public import Silmaril.SSA.Krishnaswami.Trans.DSubst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/DSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

namespace LTm

variable {Γ Δ : Ctx S} {L M : S.LTy} {P : S.CTy} {A B A' : S.Ty}

theorem proof_D_ren (u : LTm S Γ L P) (ρ : Ren Γ Δ) : D (u.ren ρ) = (D u).ren (P.extRen ρ) := by
  induction u generalizing Δ with
  | stoup => rfl
  | fst t ih => simp only [LTm.ren, D, ih, Tm.ren_substTop, Tm.ren, Ren.lift]
  | snd t ih => simp only [LTm.ren, D, ih, Tm.ren_substTop, Tm.ren, Ren.lift]
  | pair t s iht ihs => simp only [LTm.ren, D, iht, ihs, Tm.ren_wk₁, Tm.ren, Ren.lift]
  | top => rfl
  | lam r ih => simp only [LTm.ren, D, ih]
  | fix s t ihs iht => simp only [LTm.ren, D, ihs, iht, Tm.ren_wk₁, Tm.ren, Ren.lift]
  | app t v ih => simp only [LTm.ren, D, ih, Tm.ren_subst₁]
  | let_ v r ih => simp only [LTm.ren, D, ih, Tm.ren, Tm.up_ren]
  | op f v r ih => simp only [LTm.ren, D, ih, Tm.ren, Tm.up_ren]
  | letpair v r ih => simp only [LTm.ren, D, ih, Tm.ren, Tm.up_ren]
  | case v r₁ r₂ ih₁ ih₂ => simp only [LTm.ren, D, ih₁, ih₂, Tm.ren, Tm.up_ren]
  | abort v => simp only [LTm.ren, D, Tm.ren, Tm.up_ren]
  | @slet _ _ _ P t u iht ihu =>
    cases P with
    | lab _ => simp only [LTm.ren, D, sletD, iht, ihu, Tm.ren_wk₁, Tm.ren]
    | reg => simp only [LTm.ren, D, sletD, iht, ihu, Tm.ren]

theorem proof_D_subst (u : LTm S Γ L P) (σ : Subst Γ Δ) :
    D (u.subst σ) = (D u).subst (P.extSubst σ) := by
  induction u generalizing Δ with
  | stoup => simp only [LTm.subst, D, Tm.subst, Subst.lift, Tm.up]
  | fst t ih =>
    simp only [LTm.subst, D, ih, Tm.subst_substTop, Tm.subst, Subst.lift, Tm.up]
  | snd t ih =>
    simp only [LTm.subst, D, ih, Tm.subst_substTop, Tm.subst, Subst.lift, Tm.up]
  | pair t s iht ihs =>
    simp only [LTm.subst, D, iht, ihs, Tm.subst_wk₁, Tm.subst, Subst.lift, Tm.up]
  | top => simp only [LTm.subst, D, Tm.subst, Subst.lift, Tm.up]
  | lam r ih => simp only [LTm.subst, D, ih]
  | fix s t ihs iht =>
    simp only [LTm.subst, D, ihs, iht, Tm.subst_wk₁, Tm.subst, Subst.lift, Tm.up]
  | app t v ih => simp only [LTm.subst, D, ih, Tm.subst_subst₁]
  | let_ v r ih => simp only [LTm.subst, D, ih, Tm.subst, Tm.up_subst]
  | op f v r ih => simp only [LTm.subst, D, ih, Tm.subst, Tm.up_subst]
  | letpair v r ih => simp only [LTm.subst, D, ih, Tm.subst, Tm.up_subst]
  | case v r₁ r₂ ih₁ ih₂ => simp only [LTm.subst, D, ih₁, ih₂, Tm.subst, Tm.up_subst]
  | abort v => simp only [LTm.subst, D, Tm.subst, Tm.up_subst]
  | @slet _ _ _ P t u iht ihu =>
    cases P with
    | lab _ => simp only [LTm.subst, D, sletD, iht, ihu, Tm.subst_wk₁, Tm.subst]
    | reg => simp only [LTm.subst, D, sletD, iht, ihu, Tm.subst]

theorem Pure.proof_D {u : LTm S Γ L P} (h : u.Pure) :
    ∃ w : Tm S .pure (P.ext Γ) L.erase, LTm.D u = w.up := by
  induction h with
  | stoup => exact ⟨.var .z, by simp only [LTm.D, Tm.up]⟩
  | fst _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w.substTop (.inl (.var .z)), by simp only [LTm.D, hw, Tm.up_substTop]⟩
  | snd _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w.substTop (.inr (.var .z)), by simp only [LTm.D, hw, Tm.up_substTop]⟩
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁⟩ := ih₁
    obtain ⟨w₂, hw₂⟩ := ih₂
    exact ⟨.case (.var .z) w₁.wk₁ w₂.wk₁, by simp only [LTm.D, hw₁, hw₂, Tm.up, Tm.up_wk₁]⟩
  | top => exact ⟨.abort (.var .z), by simp only [LTm.D, Tm.up]⟩
  | lam _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w, by simp only [LTm.D, hw]⟩
  | app v _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w.subst₁ v, by simp only [LTm.D, hw, Tm.up_subst₁]⟩
  | let_ v _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨.let_ v w, by simp only [LTm.D, hw, Tm.up]⟩
  | letpair v _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨.letpair v w, by simp only [LTm.D, hw, Tm.up]⟩
  | case v _ _ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁⟩ := ih₁
    obtain ⟨w₂, hw₂⟩ := ih₂
    exact ⟨.case v w₁ w₂, by simp only [LTm.D, hw₁, hw₂, Tm.up]⟩
  | abort v => exact ⟨.abort v, by simp only [LTm.D, Tm.up]⟩
  | @slet _ _ _ P _ _ _ _ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁⟩ := ih₁
    obtain ⟨w₂, hw₂⟩ := ih₂
    cases P with
    | lab _ => exact ⟨.let_ w₂ w₁.wk₁, by simp only [LTm.D, sletD, hw₁, hw₂, Tm.up, Tm.up_wk₁]⟩
    | reg => exact ⟨.let_ w₂ w₁, by simp only [LTm.D, sletD, hw₁, hw₂, Tm.up]⟩

end LTm

end SSA
