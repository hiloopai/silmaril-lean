module

public import Silmaril.SSA.Krishnaswami599.Sig.SSubst.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.EEqv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/SSubst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated


variable {S : Sig}

namespace EEqv

variable {𝒩 : S.ThrDes}
  {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop}
  {Γ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

open _root_.SSA.Designated.ETm in
theorem proof_ssubst_left
    (hA : ∀ {Γ₀ Γ : Ctx S} {L L₀ : S.LTy} {e e' : ETm 𝒩 Γ₀ L .reg} (σ : Subst Γ₀ Γ)
      (θ : ETm 𝒩 Γ L₀ (.lab L)), Ax e e' →
      EEqv Ax ((e.subst σ).ssubst θ) ((e'.subst σ).ssubst θ))
    {u u' : ETm 𝒩 Γ L P} (h : EEqv Ax u u') (θ : ETm 𝒩 Γ L₀ (.lab L)) :
    EEqv Ax (u.ssubst θ) (u'.ssubst θ) := by
  induction h generalizing L₀ with
  | refl u => exact .refl _
  | symm _ ih => exact (ih θ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ θ).trans (ih₂ θ)
  | fst_congr _ ih => exact .fst_congr (ih θ)
  | snd_congr _ ih => exact .snd_congr (ih θ)
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr (ih₁ θ) (ih₂ θ)
  | lam_congr _ ih => exact .lam_congr (ih _)
  | fix_congr _ ht ih₁ _ => exact .fix_congr (ih₁ θ) ht
  | app_congr _ hv ih => exact .app_congr (ih θ) hv
  | let_congr hv _ ih => exact .let_congr hv (ih _)
  | op_congr f hv _ ih => exact .op_congr f hv (ih _)
  | letpair_congr hv _ ih => exact .letpair_congr hv (ih _)
  | case_congr hv _ _ ih₁ ih₂ => exact .case_congr hv (ih₁ _) (ih₂ _)
  | abort_congr hv => exact .abort_congr hv
  | slet_congr _ hu ih₁ _ => exact .slet_congr (ih₁ θ) hu
  | arr_beta r v =>
    simpa only [ETm.ssubst, ssubst_wk_subst₁] using EEqv.arr_beta (r.ssubst θ.wk) v
  | arr_eta t =>
    simpa only [ETm.ssubst, wk_ssubst] using EEqv.arr_eta (t.ssubst θ)
  | fst_pair t s => exact .fst_pair _ _
  | snd_pair t s => exact .snd_pair _ _
  | pair_eta t => exact .pair_eta _
  | top_eta t => exact .top_eta _
  | letpair_beta v w r =>
    simpa only [ETm.ssubst, ssubst_wk_subst₂] using EEqv.letpair_beta v w (r.ssubst θ.wk.wk)
  | letpair_eta v r =>
    simpa only [ETm.ssubst, ssubst_wk_subst₁, ssubst_wk_subst_pair] using
      EEqv.letpair_eta v (r.ssubst θ.wk)
  | case_beta_l v r₁ r₂ =>
    simpa only [ETm.ssubst, ssubst_wk_subst₁] using
      EEqv.case_beta_l v (r₁.ssubst θ.wk) (r₂.ssubst θ.wk)
  | case_beta_r v r₁ r₂ =>
    simpa only [ETm.ssubst, ssubst_wk_subst₁] using
      EEqv.case_beta_r v (r₁.ssubst θ.wk) (r₂.ssubst θ.wk)
  | case_eta v r =>
    simpa only [ETm.ssubst, ssubst_wk_subst₁, ssubst_wk_substTop] using
      EEqv.case_eta v (r.ssubst θ.wk)
  | zero_eta v r =>
    simpa only [ETm.ssubst, ssubst_wk_subst₁] using EEqv.zero_eta v (r.ssubst θ.wk)
  | let_beta v r =>
    simpa only [ETm.ssubst, ssubst_wk_subst₁] using EEqv.let_beta v (r.ssubst θ.wk)
  | slet_beta t u =>
    simpa only [ETm.ssubst, ssubst_ssubst] using EEqv.slet_beta (t.ssubst θ) u
  | fix_beta s t =>
    simpa only [ETm.ssubst, ssubst_ssubst] using EEqv.fix_beta (s.ssubst θ) t
  | fix_nat s u t =>
    simpa only [ETm.ssubst, ssubst_ssubst] using EEqv.fix_nat (s.ssubst θ) u t
  | fix_diag s t =>
    simpa only [ETm.ssubst, ssubst_ssubst] using EEqv.fix_diag (s.ssubst θ) t
  | fix_unif s h t t' hp hprem _ =>
    simpa only [ETm.ssubst, ssubst_ssubst] using EEqv.fix_unif (s.ssubst θ) h t t' hp hprem
  | fork_congr hc _ _ ih₂ => exact .fork_congr hc (ih₂ _)
  | join_congr hv _ ih => exact .join_congr hv (ih θ)
  | detach_congr hv _ ih => exact .detach_congr hv (ih θ)
  | newlock_congr _ ih => exact .newlock_congr (ih _)
  | acquire_congr hv _ ih => exact .acquire_congr hv (ih θ)
  | release_congr hv _ ih => exact .release_congr hv (ih θ)
  | destroy_congr hv _ ih => exact .destroy_congr hv (ih θ)
  | ax σ hax => exact hA σ θ hax

end EEqv

namespace ETm

variable {𝒩 : S.ThrDes} {Γ : Ctx S} {L L₀ : S.LTy}

theorem proof_choice_ssubst (F : S.Flip) (e e' : ETm 𝒩 Γ L .reg)
    (θ : ETm 𝒩 Γ L₀ (.lab L)) :
    (choice F e e').ssubst θ = choice F (e.ssubst θ) (e'.ssubst θ) := by
  show ETm.op _ F.unit (.case F.scrut (e.wk.wk.ssubst θ.wk.wk) (e'.wk.wk.ssubst θ.wk.wk)) = _
  rw [← wk_ssubst, ← wk_ssubst, ← wk_ssubst, ← wk_ssubst]
  rfl

end ETm

namespace FlipAx

variable {F : S.Flip} {𝒩 : S.ThrDes} {Γ : Ctx S} {L L₀ : S.LTy}

open _root_.SSA.Designated.ETm in
theorem proof_ssubst {e e' : ETm 𝒩 Γ L .reg} (h : FlipAx F 𝒩 e e')
    (θ : ETm 𝒩 Γ L₀ (.lab L)) : FlipAx F 𝒩 (e.ssubst θ) (e'.ssubst θ) := by
  cases h with
  | discard =>
    have := FlipAx.discard (F := F) (𝒩 := 𝒩) (e'.ssubst θ)
    simpa only [ETm.ssubst, ETm.wk_ssubst] using this
  | swap e e' => simpa only [ETm.proof_choice_ssubst] using FlipAx.swap (e.ssubst θ) (e'.ssubst θ)
  | assoc e₁ e₂ e₃ =>
    simpa only [ETm.proof_choice_ssubst] using
      FlipAx.assoc (e₁.ssubst θ) (e₂.ssubst θ) (e₃.ssubst θ)
  | commute g u e =>
    have := FlipAx.commute (F := F) g u (e.ssubst θ.wk.wk)
    have e2 : (e.ren Ren.swap).ssubst θ.wk.wk = (e.ssubst θ.wk.wk).ren Ren.swap := by
      rw [ETm.ren_ssubst]
      congr 1
      show _ = ((θ.ren Ren.wk).ren Ren.wk).ren Ren.swap
      rw [ETm.ren_ren, ETm.ren_ren]
      show (θ.ren Ren.wk).ren Ren.wk = _
      rw [ETm.ren_ren]
      rfl
    simpa only [ETm.ssubst, e2] using this

end FlipAx

end SSA.Designated
