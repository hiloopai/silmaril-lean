module

public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Conserv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/Conserv.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

variable {S : Sig}

namespace ETm

variable {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

theorem Pure.proof_collapse {u : ETm 𝒩 Γ L P} (h : u.Pure) : u.collapse.Pure := by
  induction h with
  | stoup => exact .stoup
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | top => exact .top
  | lam _ ih => exact .lam ih
  | app v _ ih => exact .app _ ih
  | let_ v _ ih => exact .let_ _ ih
  | letpair v _ ih => exact .letpair _ ih
  | case v _ _ ih₁ ih₂ => exact .case _ ih₁ ih₂
  | abort v => exact .abort _
  | slet _ _ ih₁ ih₂ => exact .slet ih₁ ih₂

end ETm

theorem EEqv.proof_collapse {𝒩 : S.ThrDes}
    {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop}
    (hA : ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm 𝒩 Γ L .reg}, Ax e e' →
      LEqv e.collapse e'.collapse)
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : ETm 𝒩 Γ L P} (h : EEqv Ax u u') :
    LEqv u.collapse u'.collapse := by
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
    simpa only [ETm.collapse, ETm.collapse_subst] using LEqv.arr_beta r.collapse v
  | arr_eta t =>
    simpa only [ETm.collapse, ETm.collapse_ren] using LEqv.arr_eta t.collapse
  | fst_pair t s => exact .fst_pair _ _
  | snd_pair t s => exact .snd_pair _ _
  | pair_eta t => exact .pair_eta _
  | top_eta t => exact .top_eta _
  | letpair_beta v w r =>
    simpa only [ETm.collapse, ETm.collapse_subst] using LEqv.letpair_beta v w r.collapse
  | letpair_eta v r =>
    simpa only [ETm.collapse, ETm.collapse_subst] using LEqv.letpair_eta v r.collapse
  | case_beta_l v r₁ r₂ =>
    simpa only [ETm.collapse, ETm.collapse_subst] using
      LEqv.case_beta_l v r₁.collapse r₂.collapse
  | case_beta_r v r₁ r₂ =>
    simpa only [ETm.collapse, ETm.collapse_subst] using
      LEqv.case_beta_r v r₁.collapse r₂.collapse
  | case_eta v r =>
    simpa only [ETm.collapse, ETm.collapse_subst] using LEqv.case_eta v r.collapse
  | zero_eta v r =>
    simpa only [ETm.collapse, ETm.collapse_subst] using LEqv.zero_eta v r.collapse
  | let_beta v r =>
    simpa only [ETm.collapse, ETm.collapse_subst] using LEqv.let_beta v r.collapse
  | slet_beta t u =>
    simpa only [ETm.collapse, ETm.collapse_ssubst] using
      LEqv.slet_beta t.collapse u.collapse
  | fix_beta s t =>
    simpa only [ETm.collapse, ETm.collapse_ssubst] using
      LEqv.fix_beta s.collapse t.collapse
  | fix_nat s u t =>
    simpa only [ETm.collapse, ETm.collapse_ssubst] using
      LEqv.fix_nat s.collapse u.collapse t.collapse
  | fix_diag s t =>
    simpa only [ETm.collapse, ETm.collapse_ssubst] using
      LEqv.fix_diag s.collapse t.collapse
  | fix_unif s h t t' hp _ ih =>
    simp only [ETm.collapse, ETm.collapse_ssubst] at ih
    simpa only [ETm.collapse, ETm.collapse_ssubst] using
      LEqv.fix_unif s.collapse h.collapse t.collapse t'.collapse
        hp.proof_collapse ih
  | fork_congr _ _ _ _ => exact .refl _
  | join_congr _ _ _ => exact .refl _
  | detach_congr _ _ _ => exact .refl _
  | newlock_congr _ _ => exact .refl _
  | acquire_congr _ _ _ => exact .refl _
  | release_congr _ _ _ => exact .refl _
  | destroy_congr _ _ _ => exact .refl _
  | ax σ hax =>
    simpa only [ETm.collapse_subst] using (hA hax).subst σ

end SSA.Designated
