module

public import Silmaril.SSA.KrishnaswamiDesignations.Sig.EEqv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/EEqv.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated


variable {S : Sig}

namespace ETm

variable {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L : S.LTy}

theorem proof_choice_subst (F : S.Flip) (e e' : ETm 𝒩 Γ L .reg) (σ : Subst Γ Δ) :
    (choice F e e').subst σ = choice F (e.subst σ) (e'.subst σ) := by
  show ETm.op _ (F.unit.subst σ) (.case (F.scrut.subst σ.lift) (e.wk.wk.subst σ.lift.lift)
    (e'.wk.wk.subst σ.lift.lift)) = _
  rw [wk_subst_lift, wk_subst_lift, wk_subst_lift, wk_subst_lift, Sig.Flip.unit_subst,
    Sig.Flip.scrut_subst]
  rfl

end ETm

namespace EEqv

variable {𝒩 : S.ThrDes}
  {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop}
  {Γ Δ : Ctx S} {L L₀ M : S.LTy} {P : S.CTy} {A B : S.Ty}

open _root_.SSA.Designated.ETm

theorem proof_ren {u u' : ETm 𝒩 Γ L P} (h : EEqv Ax u u') (ρ : Ren Γ Δ) : EEqv Ax (u.ren ρ) (u'.ren ρ) := by
  induction h generalizing Δ with
  | refl u => exact .refl _
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ ρ).trans (ih₂ ρ)
  | fst_congr _ ih => exact .fst_congr (ih ρ)
  | snd_congr _ ih => exact .snd_congr (ih ρ)
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr (ih₁ ρ) (ih₂ ρ)
  | lam_congr _ ih => exact .lam_congr (ih _)
  | fix_congr _ _ ih₁ ih₂ => exact .fix_congr (ih₁ ρ) (ih₂ ρ)
  | app_congr _ hv ih => exact .app_congr (ih ρ) (hv.ren ρ)
  | let_congr hv _ ih => exact .let_congr (hv.ren ρ) (ih _)
  | op_congr f hv _ ih => exact .op_congr f (hv.ren ρ) (ih _)
  | letpair_congr hv _ ih => exact .letpair_congr (hv.ren ρ) (ih _)
  | case_congr hv _ _ ih₁ ih₂ => exact .case_congr (hv.ren ρ) (ih₁ _) (ih₂ _)
  | abort_congr hv => exact .abort_congr (hv.ren ρ)
  | slet_congr _ _ ih₁ ih₂ => exact .slet_congr (ih₁ ρ) (ih₂ ρ)
  | arr_beta r v =>
    simpa only [ETm.ren, ren_subst₁] using EEqv.arr_beta (r.ren ρ.lift) (v.ren ρ)
  | arr_eta t =>
    simpa only [ETm.ren, wk_ren_lift, Tm.ren, Ren.lift] using EEqv.arr_eta (t.ren ρ)
  | fst_pair t s => exact .fst_pair _ _
  | snd_pair t s => exact .snd_pair _ _
  | pair_eta t => exact .pair_eta _
  | top_eta t => exact .top_eta _
  | letpair_beta v w r =>
    simpa only [ETm.ren, Tm.ren, ren_subst₂] using
      EEqv.letpair_beta (v.ren ρ) (w.ren ρ) (r.ren ρ.lift.lift)
  | letpair_eta v r =>
    simpa only [ETm.ren, ren_subst₁, ren_subst_pair] using
      EEqv.letpair_eta (v.ren ρ) (r.ren ρ.lift)
  | case_beta_l v r₁ r₂ =>
    simpa only [ETm.ren, Tm.ren, ren_subst₁] using
      EEqv.case_beta_l (v.ren ρ) (r₁.ren ρ.lift) (r₂.ren ρ.lift)
  | case_beta_r v r₁ r₂ =>
    simpa only [ETm.ren, Tm.ren, ren_subst₁] using
      EEqv.case_beta_r (v.ren ρ) (r₁.ren ρ.lift) (r₂.ren ρ.lift)
  | case_eta v r =>
    simpa only [ETm.ren, Tm.ren, ren_subst₁, ren_substTop, Ren.lift] using
      EEqv.case_eta (v.ren ρ) (r.ren ρ.lift)
  | zero_eta v r =>
    simpa only [ETm.ren, ren_subst₁] using EEqv.zero_eta (v.ren ρ) (r.ren ρ.lift)
  | let_beta v r =>
    simpa only [ETm.ren, ren_subst₁] using EEqv.let_beta (v.ren ρ) (r.ren ρ.lift)
  | slet_beta t u =>
    simpa only [ETm.ren, ren_ssubst] using EEqv.slet_beta (t.ren ρ) (u.ren ρ)
  | fix_beta s t =>
    simpa only [ETm.ren, ren_ssubst] using EEqv.fix_beta (s.ren ρ) (t.ren ρ)
  | fix_nat s u t =>
    simpa only [ETm.ren, ren_ssubst] using EEqv.fix_nat (s.ren ρ) (u.ren ρ) (t.ren ρ)
  | fix_diag s t =>
    simpa only [ETm.ren, ren_ssubst] using EEqv.fix_diag (s.ren ρ) (t.ren ρ)
  | fix_unif s h t t' hp _ ih =>
    have prem := ih ρ
    simp only [ETm.ren, ren_ssubst] at prem
    simpa only [ETm.ren, ren_ssubst] using
      EEqv.fix_unif (s.ren ρ) (h.ren ρ) (t.ren ρ) (t'.ren ρ) (hp.ren ρ) prem
  | fork_congr _ _ ih₁ ih₂ => exact .fork_congr (ih₁ ρ) (ih₂ _)
  | join_congr hv _ ih => exact .join_congr (hv.ren ρ) (ih ρ)
  | detach_congr hv _ ih => exact .detach_congr (hv.ren ρ) (ih ρ)
  | newlock_congr _ ih => exact .newlock_congr (ih _)
  | acquire_congr hv _ ih => exact .acquire_congr (hv.ren ρ) (ih ρ)
  | release_congr hv _ ih => exact .release_congr (hv.ren ρ) (ih ρ)
  | destroy_congr hv _ ih => exact .destroy_congr (hv.ren ρ) (ih ρ)
  | ax τ hax =>
    rw [ETm.ren_subst, ETm.ren_subst]
    exact .ax _ hax

theorem proof_subst {u u' : ETm 𝒩 Γ L P} (h : EEqv Ax u u') (σ : Subst Γ Δ) :
    EEqv Ax (u.subst σ) (u'.subst σ) := by
  induction h generalizing Δ with
  | refl u => exact .refl _
  | symm _ ih => exact (ih σ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ σ).trans (ih₂ σ)
  | fst_congr _ ih => exact .fst_congr (ih σ)
  | snd_congr _ ih => exact .snd_congr (ih σ)
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr (ih₁ σ) (ih₂ σ)
  | lam_congr _ ih => exact .lam_congr (ih _)
  | fix_congr _ _ ih₁ ih₂ => exact .fix_congr (ih₁ σ) (ih₂ σ)
  | app_congr _ hv ih => exact .app_congr (ih σ) (hv.subst σ)
  | let_congr hv _ ih => exact .let_congr (hv.subst σ) (ih _)
  | op_congr f hv _ ih => exact .op_congr f (hv.subst σ) (ih _)
  | letpair_congr hv _ ih => exact .letpair_congr (hv.subst σ) (ih _)
  | case_congr hv _ _ ih₁ ih₂ => exact .case_congr (hv.subst σ) (ih₁ _) (ih₂ _)
  | abort_congr hv => exact .abort_congr (hv.subst σ)
  | slet_congr _ _ ih₁ ih₂ => exact .slet_congr (ih₁ σ) (ih₂ σ)
  | arr_beta r v =>
    simpa only [ETm.subst, subst_subst₁] using EEqv.arr_beta (r.subst σ.lift) (v.subst σ)
  | arr_eta t =>
    simpa only [ETm.subst, wk_subst_lift, Tm.subst, Subst.lift, Tm.up] using
      EEqv.arr_eta (t.subst σ)
  | fst_pair t s => exact .fst_pair _ _
  | snd_pair t s => exact .snd_pair _ _
  | pair_eta t => exact .pair_eta _
  | top_eta t => exact .top_eta _
  | letpair_beta v w r =>
    simpa only [ETm.subst, Tm.subst, subst_subst₂] using
      EEqv.letpair_beta (v.subst σ) (w.subst σ) (r.subst σ.lift.lift)
  | letpair_eta v r =>
    simpa only [ETm.subst, subst_subst₁, subst_subst_pair] using
      EEqv.letpair_eta (v.subst σ) (r.subst σ.lift)
  | case_beta_l v r₁ r₂ =>
    simpa only [ETm.subst, Tm.subst, subst_subst₁] using
      EEqv.case_beta_l (v.subst σ) (r₁.subst σ.lift) (r₂.subst σ.lift)
  | case_beta_r v r₁ r₂ =>
    simpa only [ETm.subst, Tm.subst, subst_subst₁] using
      EEqv.case_beta_r (v.subst σ) (r₁.subst σ.lift) (r₂.subst σ.lift)
  | case_eta v r =>
    simpa only [ETm.subst, Tm.subst, subst_subst₁, subst_substTop, Subst.lift, Tm.up] using
      EEqv.case_eta (v.subst σ) (r.subst σ.lift)
  | zero_eta v r =>
    simpa only [ETm.subst, subst_subst₁] using EEqv.zero_eta (v.subst σ) (r.subst σ.lift)
  | let_beta v r =>
    simpa only [ETm.subst, subst_subst₁] using EEqv.let_beta (v.subst σ) (r.subst σ.lift)
  | slet_beta t u =>
    simpa only [ETm.subst, subst_ssubst] using EEqv.slet_beta (t.subst σ) (u.subst σ)
  | fix_beta s t =>
    simpa only [ETm.subst, subst_ssubst] using EEqv.fix_beta (s.subst σ) (t.subst σ)
  | fix_nat s u t =>
    simpa only [ETm.subst, subst_ssubst] using
      EEqv.fix_nat (s.subst σ) (u.subst σ) (t.subst σ)
  | fix_diag s t =>
    simpa only [ETm.subst, subst_ssubst] using EEqv.fix_diag (s.subst σ) (t.subst σ)
  | fix_unif s h t t' hp _ ih =>
    have prem := ih σ
    simp only [ETm.subst, subst_ssubst] at prem
    simpa only [ETm.subst, subst_ssubst] using
      EEqv.fix_unif (s.subst σ) (h.subst σ) (t.subst σ) (t'.subst σ) (hp.subst σ) prem
  | fork_congr _ _ ih₁ ih₂ => exact .fork_congr (ih₁ σ) (ih₂ _)
  | join_congr hv _ ih => exact .join_congr (hv.subst σ) (ih σ)
  | detach_congr hv _ ih => exact .detach_congr (hv.subst σ) (ih σ)
  | newlock_congr _ ih => exact .newlock_congr (ih _)
  | acquire_congr hv _ ih => exact .acquire_congr (hv.subst σ) (ih σ)
  | release_congr hv _ ih => exact .release_congr (hv.subst σ) (ih σ)
  | destroy_congr hv _ ih => exact .destroy_congr (hv.subst σ) (ih σ)
  | ax τ hax =>
    rw [ETm.subst_subst, ETm.subst_subst]
    exact .ax _ hax

theorem proof_mono
    {Ax' : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop}
    (hA : ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm 𝒩 Γ L .reg}, Ax e e' → Ax' e e')
    {u u' : ETm 𝒩 Γ L P} (h : EEqv Ax u u') : EEqv Ax' u u' := by
  induction h with
  | refl u => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | fst_congr _ ih => exact .fst_congr ih
  | snd_congr _ ih => exact .snd_congr ih
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr ih₁ ih₂
  | lam_congr _ ih => exact .lam_congr ih
  | fix_congr _ _ ih₁ ih₂ => exact .fix_congr ih₁ ih₂
  | app_congr _ hv ih => exact .app_congr ih hv
  | let_congr hv _ ih => exact .let_congr hv ih
  | op_congr f hv _ ih => exact .op_congr f hv ih
  | letpair_congr hv _ ih => exact .letpair_congr hv ih
  | case_congr hv _ _ ih₁ ih₂ => exact .case_congr hv ih₁ ih₂
  | abort_congr hv => exact .abort_congr hv
  | slet_congr _ _ ih₁ ih₂ => exact .slet_congr ih₁ ih₂
  | arr_beta r v => exact .arr_beta r v
  | arr_eta t => exact .arr_eta t
  | fst_pair t s => exact .fst_pair _ _
  | snd_pair t s => exact .snd_pair _ _
  | pair_eta t => exact .pair_eta _
  | top_eta t => exact .top_eta _
  | letpair_beta v w r => exact .letpair_beta v w r
  | letpair_eta v r => exact .letpair_eta v r
  | case_beta_l v r₁ r₂ => exact .case_beta_l v r₁ r₂
  | case_beta_r v r₁ r₂ => exact .case_beta_r v r₁ r₂
  | case_eta v r => exact .case_eta v r
  | zero_eta v r => exact .zero_eta v r
  | let_beta v r => exact .let_beta v r
  | slet_beta t u => exact .slet_beta t u
  | fix_beta s t => exact .fix_beta s t
  | fix_nat s u t => exact .fix_nat s u t
  | fix_diag s t => exact .fix_diag s t
  | fix_unif s h t t' hp _ ih => exact .fix_unif s h t t' hp ih
  | fork_congr _ _ ih₁ ih₂ => exact .fork_congr ih₁ ih₂
  | join_congr hv _ ih => exact .join_congr hv ih
  | detach_congr hv _ ih => exact .detach_congr hv ih
  | newlock_congr _ ih => exact .newlock_congr ih
  | acquire_congr hv _ ih => exact .acquire_congr hv ih
  | release_congr hv _ ih => exact .release_congr hv ih
  | destroy_congr hv _ ih => exact .destroy_congr hv ih
  | ax τ hax => exact .ax τ (hA hax)

end EEqv

namespace FlipAx

variable {F : S.Flip} {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L : S.LTy}

open _root_.SSA.Designated.ETm in
theorem proof_subst {e e' : ETm 𝒩 Γ L .reg} (h : FlipAx F 𝒩 e e') (σ : Subst Γ Δ) :
    FlipAx F 𝒩 (e.subst σ) (e'.subst σ) := by
  cases h with
  | discard =>
    have := FlipAx.discard (F := F) (𝒩 := 𝒩) (e'.subst σ)
    simpa only [ETm.subst, ETm.wk_subst_lift, Sig.Flip.unit_subst] using this
  | swap e e' => simpa only [ETm.proof_choice_subst] using FlipAx.swap (e.subst σ) (e'.subst σ)
  | assoc e₁ e₂ e₃ =>
    simpa only [ETm.proof_choice_subst] using FlipAx.assoc (e₁.subst σ) (e₂.subst σ) (e₃.subst σ)
  | commute g u e =>
    have := FlipAx.commute (F := F) g (u.subst σ) (e.subst σ.lift.lift)
    have e1 : (u.wk (B := S.etrg F.op)).subst σ.lift = (u.subst σ).wk := Tm.subst_wk u σ
    have e2 : (e.ren Ren.swap).subst σ.lift.lift = (e.subst σ.lift.lift).ren Ren.swap := by
      rw [ETm.subst_ren, ETm.ren_subst]
      congr 1
      funext A x
      match x with
      | .z => rfl
      | .s .z => rfl
      | .s (.s x) =>
        show ((σ x).wk).wk = (((σ x).wk).wk).ren Ren.swap
        rw [Tm.ren_ren, Tm.ren_ren]
        show Tm.ren _ (Tm.ren _ (σ x)) = _
        rw [Tm.ren_ren]
        rfl
    simpa only [ETm.subst, Sig.Flip.unit_subst, e1, e2] using this

end FlipAx

theorem LEqv.proof_toE {𝒩 : S.ThrDes}
    (Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop)
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} (h : LEqv u u') :
    EEqv Ax (u.toDesignated 𝒩) (u'.toDesignated 𝒩) := by
  induction h with
  | refl u => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | fst_congr _ ih => exact .fst_congr ih
  | snd_congr _ ih => exact .snd_congr ih
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr ih₁ ih₂
  | lam_congr _ ih => exact .lam_congr ih
  | fix_congr _ _ ih₁ ih₂ => exact .fix_congr ih₁ ih₂
  | app_congr _ hv ih => exact .app_congr ih hv
  | let_congr hv _ ih => exact .let_congr hv ih
  | op_congr f hv _ ih => exact .op_congr f hv ih
  | letpair_congr hv _ ih => exact .letpair_congr hv ih
  | case_congr hv _ _ ih₁ ih₂ => exact .case_congr hv ih₁ ih₂
  | abort_congr hv => exact .abort_congr hv
  | slet_congr _ _ ih₁ ih₂ => exact .slet_congr ih₁ ih₂
  | arr_beta r v =>
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_subst] using EEqv.arr_beta (Ax := Ax) (r.toDesignated 𝒩) v
  | arr_eta t =>
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_ren] using EEqv.arr_eta (Ax := Ax) (t.toDesignated 𝒩)
  | fst_pair t s => exact .fst_pair _ _
  | snd_pair t s => exact .snd_pair _ _
  | pair_eta t => exact .pair_eta _
  | top_eta t => exact .top_eta _
  | letpair_beta v w r =>
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_subst] using EEqv.letpair_beta (Ax := Ax) v w (r.toDesignated 𝒩)
  | letpair_eta v r =>
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_subst] using EEqv.letpair_eta (Ax := Ax) v (r.toDesignated 𝒩)
  | case_beta_l v r₁ r₂ =>
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_subst] using
      EEqv.case_beta_l (Ax := Ax) v (r₁.toDesignated 𝒩) (r₂.toDesignated 𝒩)
  | case_beta_r v r₁ r₂ =>
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_subst] using
      EEqv.case_beta_r (Ax := Ax) v (r₁.toDesignated 𝒩) (r₂.toDesignated 𝒩)
  | case_eta v r =>
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_subst] using EEqv.case_eta (Ax := Ax) v (r.toDesignated 𝒩)
  | zero_eta v r =>
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_subst] using EEqv.zero_eta (Ax := Ax) v (r.toDesignated 𝒩)
  | let_beta v r =>
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_subst] using EEqv.let_beta (Ax := Ax) v (r.toDesignated 𝒩)
  | slet_beta t u =>
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_ssubst] using
      EEqv.slet_beta (Ax := Ax) (t.toDesignated 𝒩) (u.toDesignated 𝒩)
  | fix_beta s t =>
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_ssubst] using
      EEqv.fix_beta (Ax := Ax) (s.toDesignated 𝒩) (t.toDesignated 𝒩)
  | fix_nat s u t =>
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_ssubst] using
      EEqv.fix_nat (Ax := Ax) (s.toDesignated 𝒩) (u.toDesignated 𝒩) (t.toDesignated 𝒩)
  | fix_diag s t =>
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_ssubst] using
      EEqv.fix_diag (Ax := Ax) (s.toDesignated 𝒩) (t.toDesignated 𝒩)
  | fix_unif s h t t' hp _ ih =>
    simp only [_root_.SSA.LTm.toDesignated, LTm.toE_ssubst] at ih
    simpa only [_root_.SSA.LTm.toDesignated, LTm.toE_ssubst] using
      EEqv.fix_unif (Ax := Ax) (s.toDesignated 𝒩) (h.toDesignated 𝒩) (t.toDesignated 𝒩) (t'.toDesignated 𝒩)
        (LTm.Pure.toE hp) ih

end SSA.Designated
