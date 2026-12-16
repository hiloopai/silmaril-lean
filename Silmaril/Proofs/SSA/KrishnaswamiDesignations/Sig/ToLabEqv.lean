module

public import Silmaril.SSA.KrishnaswamiCAS.Sig.ToLabEqv.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.EEqv.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ToLabSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/ToLabEqv.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

variable {S : Sig} {𝒩 : S.ThrDes}

local notation "S⁺" => 𝒩.withThr

theorem EEqv.proof_toLab
    {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop}
    (hAx : ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm 𝒩 Γ L .reg}, Ax e e' →
      LEqv e.toLab e'.toLab)
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {e e' : ETm 𝒩 Γ L P} (h : EEqv Ax e e') :
    LEqv e.toLab e'.toLab := by
  induction h with
  | refl u => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | fst_congr _ ih => exact .fst_congr ih
  | snd_congr _ ih => exact .snd_congr ih
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr ih₁ ih₂
  | lam_congr _ ih => exact .lam_congr ih
  | fix_congr _ _ ih₁ ih₂ => exact .fix_congr ih₁ ih₂
  | app_congr _ hv ih => exact .app_congr ih hv.lift
  | let_congr hv _ ih => exact .let_congr hv.lift ih
  | op_congr f hv _ ih => exact LEqv.op_congr (S := S⁺) (.inl f) hv.lift ih
  | letpair_congr hv _ ih => exact .letpair_congr hv.lift ih
  | case_congr hv _ _ ih₁ ih₂ => exact .case_congr hv.lift ih₁ ih₂
  | abort_congr hv => exact .abort_congr hv.lift
  | slet_congr _ _ ih₁ ih₂ => exact .slet_congr ih₁ ih₂
  | arr_beta r v =>
    simpa only [ETm.toLab, ETm.toLab_subst₁] using LEqv.arr_beta (S := S⁺) r.toLab v.lift
  | arr_eta t =>
    simpa only [ETm.toLab, ETm.toLab_wk, Tm.lift, Var.lift] using LEqv.arr_eta (S := S⁺) t.toLab
  | fst_pair t s => exact .fst_pair _ _
  | snd_pair t s => exact .snd_pair _ _
  | pair_eta t => exact .pair_eta _
  | top_eta t => exact .top_eta _
  | letpair_beta v w r =>
    simpa only [ETm.toLab, Tm.lift, ETm.toLab_subst₂] using
      LEqv.letpair_beta (S := S⁺) v.lift w.lift r.toLab
  | letpair_eta v r =>
    simpa only [ETm.toLab, ETm.toLab_subst₁, ETm.toLab_subst_pair] using
      LEqv.letpair_eta (S := S⁺) v.lift r.toLab
  | case_beta_l v r₁ r₂ =>
    simpa only [ETm.toLab, Tm.lift, ETm.toLab_subst₁] using
      LEqv.case_beta_l (S := S⁺) v.lift r₁.toLab r₂.toLab
  | case_beta_r v r₁ r₂ =>
    simpa only [ETm.toLab, Tm.lift, ETm.toLab_subst₁] using
      LEqv.case_beta_r (S := S⁺) v.lift r₁.toLab r₂.toLab
  | case_eta v r =>
    simpa only [ETm.toLab, ETm.toLab_subst₁, ETm.toLab_substTop, Tm.lift, Var.lift] using
      LEqv.case_eta (S := S⁺) v.lift r.toLab
  | zero_eta v r =>
    simpa only [ETm.toLab, ETm.toLab_subst₁] using LEqv.zero_eta (S := S⁺) v.lift r.toLab
  | let_beta v r =>
    simpa only [ETm.toLab, ETm.toLab_subst₁] using LEqv.let_beta (S := S⁺) v.lift r.toLab
  | slet_beta t u =>
    simpa only [ETm.toLab, ETm.toLab_ssubst] using LEqv.slet_beta (S := S⁺) t.toLab u.toLab
  | fix_beta s t =>
    simpa only [ETm.toLab, ETm.toLab_ssubst] using LEqv.fix_beta (S := S⁺) s.toLab t.toLab
  | fix_nat s u t =>
    simpa only [ETm.toLab, ETm.toLab_ssubst] using
      LEqv.fix_nat (S := S⁺) s.toLab u.toLab t.toLab
  | fix_diag s t =>
    simpa only [ETm.toLab, ETm.toLab_ssubst] using LEqv.fix_diag (S := S⁺) s.toLab t.toLab
  | fix_unif s h t t' hp _ ih =>
    simp only [ETm.toLab, ETm.toLab_ssubst] at ih
    simpa only [ETm.toLab, ETm.toLab_ssubst] using
      LEqv.fix_unif (S := S⁺) s.toLab h.toLab t.toLab t'.toLab hp.toLab ih
  | fork_congr _ _ ihc ihr =>
    exact LEqv.op_congr (S := S⁺) (.inr .fork) (.refl _)
      (.case_congr (.refl _) ihr.wk₁ (.slet_congr (.refl _) ihc.wk.wk))
  | join_congr hv _ ih => exact LEqv.op_congr (S := S⁺) (.inr .join) hv.lift ih.wk
  | detach_congr hv _ ih => exact LEqv.op_congr (S := S⁺) (.inr .detach) hv.lift ih.wk
  | newlock_congr _ ih => exact LEqv.op_congr (S := S⁺) (.inr .newlock) (.refl _) ih
  | acquire_congr hv _ ih => exact LEqv.op_congr (S := S⁺) (.inr .acquire) hv.lift ih.wk
  | release_congr hv _ ih => exact LEqv.op_congr (S := S⁺) (.inr .release) hv.lift ih.wk
  | destroy_congr hv _ ih => exact LEqv.op_congr (S := S⁺) (.inr .destroy) hv.lift ih.wk
  | ax σ hax =>
    rw [ETm.toLab_subst _ (Subst.OverL.liftS σ), ETm.toLab_subst _ (Subst.OverL.liftS σ)]
    exact (hAx hax).subst _

end SSA.Designated
