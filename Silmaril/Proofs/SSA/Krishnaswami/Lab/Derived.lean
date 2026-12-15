module

public import Silmaril.SSA.Krishnaswami.Lab.Derived.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Derived.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

namespace VEqv

variable {Γ Δ : Ctx S} {A B : S.Ty}

theorem proof_ren {v v' : Tm S .pure Γ A} (h : VEqv v v') (ρ : Ren Γ Δ) :
    VEqv (v.ren ρ) (v'.ren ρ) := by
  induction h generalizing Δ with
  | refl v => exact .refl _
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ ρ).trans (ih₂ ρ)
  | pop_congr p _ ih => exact .pop_congr p (ih ρ)
  | let_congr _ _ ihv ihw => exact .let_congr (ihv ρ) (ihw _)
  | pair_congr _ _ ihv ihw => exact .pair_congr (ihv ρ) (ihw ρ)
  | letpair_congr _ _ ihv ihw => exact .letpair_congr (ihv ρ) (ihw _)
  | inl_congr _ ih => exact .inl_congr (ih ρ)
  | inr_congr _ ih => exact .inr_congr (ih ρ)
  | case_congr _ _ _ ihv ih₁ ih₂ => exact .case_congr (ihv ρ) (ih₁ _) (ih₂ _)
  | abort_congr _ ih => exact .abort_congr (ih ρ)
  | let_beta v e =>
    simpa only [Tm.ren, Tm.ren_subst₁] using VEqv.let_beta (v.ren ρ) (e.ren ρ.lift)
  | pair_beta v w e =>
    simpa only [Tm.ren, SubstAlg.tm_ren_subst₂] using
      VEqv.pair_beta (v.ren ρ) (w.ren ρ) (e.ren ρ.lift.lift)
  | pair_eta v e =>
    simpa only [Tm.ren, Tm.ren_subst₁, SubstAlg.tm_ren_subst_pair] using
      VEqv.pair_eta (v.ren ρ) (e.ren ρ.lift)
  | case_beta_l v e e' =>
    simpa only [Tm.ren, Tm.ren_subst₁] using
      VEqv.case_beta_l (v.ren ρ) (e.ren ρ.lift) (e'.ren ρ.lift)
  | case_beta_r v e e' =>
    simpa only [Tm.ren, Tm.ren_subst₁] using
      VEqv.case_beta_r (v.ren ρ) (e.ren ρ.lift) (e'.ren ρ.lift)
  | case_eta v e =>
    simpa only [Tm.ren, Tm.ren_subst₁, SubstAlg.tm_ren_substTop, Ren.lift] using
      VEqv.case_eta (v.ren ρ) (e.ren ρ.lift)
  | zero_eta v e =>
    simpa only [Tm.ren, Tm.ren_subst₁] using VEqv.zero_eta (v.ren ρ) (e.ren ρ.lift)
  | unit_eta v => exact .unit_eta _

theorem proof_subst {v v' : Tm S .pure Γ A} (h : VEqv v v') (σ : Subst Γ Δ) :
    VEqv (v.subst σ) (v'.subst σ) := by
  induction h generalizing Δ with
  | refl v => exact .refl _
  | symm _ ih => exact (ih σ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ σ).trans (ih₂ σ)
  | pop_congr p _ ih => exact .pop_congr p (ih σ)
  | let_congr _ _ ihv ihw => exact .let_congr (ihv σ) (ihw _)
  | pair_congr _ _ ihv ihw => exact .pair_congr (ihv σ) (ihw σ)
  | letpair_congr _ _ ihv ihw => exact .letpair_congr (ihv σ) (ihw _)
  | inl_congr _ ih => exact .inl_congr (ih σ)
  | inr_congr _ ih => exact .inr_congr (ih σ)
  | case_congr _ _ _ ihv ih₁ ih₂ => exact .case_congr (ihv σ) (ih₁ _) (ih₂ _)
  | abort_congr _ ih => exact .abort_congr (ih σ)
  | let_beta v e =>
    simpa only [Tm.subst, Tm.subst_subst₁] using VEqv.let_beta (v.subst σ) (e.subst σ.lift)
  | pair_beta v w e =>
    simpa only [Tm.subst, SubstAlg.tm_subst_subst₂] using
      VEqv.pair_beta (v.subst σ) (w.subst σ) (e.subst σ.lift.lift)
  | pair_eta v e =>
    simpa only [Tm.subst, Tm.subst_subst₁, SubstAlg.tm_subst_subst_pair] using
      VEqv.pair_eta (v.subst σ) (e.subst σ.lift)
  | case_beta_l v e e' =>
    simpa only [Tm.subst, Tm.subst_subst₁] using
      VEqv.case_beta_l (v.subst σ) (e.subst σ.lift) (e'.subst σ.lift)
  | case_beta_r v e e' =>
    simpa only [Tm.subst, Tm.subst_subst₁] using
      VEqv.case_beta_r (v.subst σ) (e.subst σ.lift) (e'.subst σ.lift)
  | case_eta v e =>
    simpa only [Tm.subst, Tm.subst_subst₁, SubstAlg.tm_subst_substTop, Subst.lift, Tm.up] using
      VEqv.case_eta (v.subst σ) (e.subst σ.lift)
  | zero_eta v e =>
    simpa only [Tm.subst, Tm.subst_subst₁] using VEqv.zero_eta (v.subst σ) (e.subst σ.lift)
  | unit_eta v => exact .unit_eta _

end VEqv

namespace VSubstEqv

variable {Γ Δ : Ctx S} {A : S.Ty}

theorem proof_lift {σ σ' : Subst Γ Δ} (h : VSubstEqv σ σ') :
    VSubstEqv (σ.lift (A := A)) (σ'.lift (A := A))
  | _, .z => .refl _
  | _, .s x => (h x).proof_ren _

end VSubstEqv

namespace VEqv

variable {Γ Δ : Ctx S} {A B C : S.Ty}

theorem proof_subst_congr : {Γ Δ : Ctx S} → {A : S.Ty} → (e : Tm S .pure Γ A) → {σ σ' : Subst Γ Δ} →
    VSubstEqv σ σ' → VEqv (e.subst σ) (e.subst σ')
  | _, _, _, .var x, _, _, h => by simpa only [Tm.subst, Tm.up_pure] using h x
  | _, _, _, .pop p a, _, _, h => .pop_congr p (proof_subst_congr a h)
  | _, _, _, .let_ a b, _, _, h => .let_congr (proof_subst_congr a h) (proof_subst_congr b h.proof_lift)
  | _, _, _, .unit, _, _, _ => .refl _
  | _, _, _, .pair a b, _, _, h => .pair_congr (proof_subst_congr a h) (proof_subst_congr b h)
  | _, _, _, .letpair a c, _, _, h =>
      .letpair_congr (proof_subst_congr a h) (proof_subst_congr c h.proof_lift.proof_lift)
  | _, _, _, .inl a, _, _, h => .inl_congr (proof_subst_congr a h)
  | _, _, _, .inr a, _, _, h => .inr_congr (proof_subst_congr a h)
  | _, _, _, .case a b c, _, _, h =>
      .case_congr (proof_subst_congr a h) (proof_subst_congr b h.proof_lift) (proof_subst_congr c h.proof_lift)
  | _, _, _, .abort a, _, _, h => .abort_congr (proof_subst_congr a h)

end VEqv

namespace LEqv

variable {Γ Δ : Ctx S} {L L₀ M : S.LTy} {P : S.CTy} {A B : S.Ty}

open LTm

theorem proof_ren {u u' : LTm S Γ L P} (h : LEqv u u') (ρ : Ren Γ Δ) : LEqv (u.ren ρ) (u'.ren ρ) := by
  induction h generalizing Δ with
  | refl u => exact .refl _
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ ρ).trans (ih₂ ρ)
  | fst_congr _ ih => exact .fst_congr (ih ρ)
  | snd_congr _ ih => exact .snd_congr (ih ρ)
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr (ih₁ ρ) (ih₂ ρ)
  | lam_congr _ ih => exact .lam_congr (ih _)
  | fix_congr _ _ ih₁ ih₂ => exact .fix_congr (ih₁ ρ) (ih₂ ρ)
  | app_congr _ hv ih => exact .app_congr (ih ρ) (hv.proof_ren ρ)
  | let_congr hv _ ih => exact .let_congr (hv.proof_ren ρ) (ih _)
  | op_congr f hv _ ih => exact .op_congr f (hv.proof_ren ρ) (ih _)
  | letpair_congr hv _ ih => exact .letpair_congr (hv.proof_ren ρ) (ih _)
  | case_congr hv _ _ ih₁ ih₂ => exact .case_congr (hv.proof_ren ρ) (ih₁ _) (ih₂ _)
  | abort_congr hv => exact .abort_congr (hv.proof_ren ρ)
  | slet_congr _ _ ih₁ ih₂ => exact .slet_congr (ih₁ ρ) (ih₂ ρ)
  | arr_beta r v =>
    simpa only [LTm.ren, ren_subst₁] using LEqv.arr_beta (r.ren ρ.lift) (v.ren ρ)
  | arr_eta t =>
    simpa only [LTm.ren, wk_ren_lift, Tm.ren, Ren.lift] using LEqv.arr_eta (t.ren ρ)
  | fst_pair t s => exact .fst_pair _ _
  | snd_pair t s => exact .snd_pair _ _
  | pair_eta t => exact .pair_eta _
  | top_eta t => exact .top_eta _
  | letpair_beta v w r =>
    simpa only [LTm.ren, Tm.ren, ren_subst₂] using
      LEqv.letpair_beta (v.ren ρ) (w.ren ρ) (r.ren ρ.lift.lift)
  | letpair_eta v r =>
    simpa only [LTm.ren, ren_subst₁, ren_subst_pair] using
      LEqv.letpair_eta (v.ren ρ) (r.ren ρ.lift)
  | case_beta_l v r₁ r₂ =>
    simpa only [LTm.ren, Tm.ren, ren_subst₁] using
      LEqv.case_beta_l (v.ren ρ) (r₁.ren ρ.lift) (r₂.ren ρ.lift)
  | case_beta_r v r₁ r₂ =>
    simpa only [LTm.ren, Tm.ren, ren_subst₁] using
      LEqv.case_beta_r (v.ren ρ) (r₁.ren ρ.lift) (r₂.ren ρ.lift)
  | case_eta v r =>
    simpa only [LTm.ren, Tm.ren, ren_subst₁, ren_substTop, Ren.lift] using
      LEqv.case_eta (v.ren ρ) (r.ren ρ.lift)
  | zero_eta v r =>
    simpa only [LTm.ren, ren_subst₁] using LEqv.zero_eta (v.ren ρ) (r.ren ρ.lift)
  | let_beta v r =>
    simpa only [LTm.ren, ren_subst₁] using LEqv.let_beta (v.ren ρ) (r.ren ρ.lift)
  | slet_beta t u =>
    simpa only [LTm.ren, ren_ssubst] using LEqv.slet_beta (t.ren ρ) (u.ren ρ)
  | fix_beta s t =>
    simpa only [LTm.ren, ren_ssubst] using LEqv.fix_beta (s.ren ρ) (t.ren ρ)
  | fix_nat s u t =>
    simpa only [LTm.ren, ren_ssubst] using LEqv.fix_nat (s.ren ρ) (u.ren ρ) (t.ren ρ)
  | fix_diag s t =>
    simpa only [LTm.ren, ren_ssubst] using LEqv.fix_diag (s.ren ρ) (t.ren ρ)
  | fix_unif s h t t' hp _ ih =>
    have prem := ih ρ
    simp only [LTm.ren, ren_ssubst] at prem
    simpa only [LTm.ren, ren_ssubst] using
      LEqv.fix_unif (s.ren ρ) (h.ren ρ) (t.ren ρ) (t'.ren ρ) (hp.ren ρ) prem

theorem proof_subst {u u' : LTm S Γ L P} (h : LEqv u u') (σ : Subst Γ Δ) :
    LEqv (u.subst σ) (u'.subst σ) := by
  induction h generalizing Δ with
  | refl u => exact .refl _
  | symm _ ih => exact (ih σ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ σ).trans (ih₂ σ)
  | fst_congr _ ih => exact .fst_congr (ih σ)
  | snd_congr _ ih => exact .snd_congr (ih σ)
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr (ih₁ σ) (ih₂ σ)
  | lam_congr _ ih => exact .lam_congr (ih _)
  | fix_congr _ _ ih₁ ih₂ => exact .fix_congr (ih₁ σ) (ih₂ σ)
  | app_congr _ hv ih => exact .app_congr (ih σ) (hv.proof_subst σ)
  | let_congr hv _ ih => exact .let_congr (hv.proof_subst σ) (ih _)
  | op_congr f hv _ ih => exact .op_congr f (hv.proof_subst σ) (ih _)
  | letpair_congr hv _ ih => exact .letpair_congr (hv.proof_subst σ) (ih _)
  | case_congr hv _ _ ih₁ ih₂ => exact .case_congr (hv.proof_subst σ) (ih₁ _) (ih₂ _)
  | abort_congr hv => exact .abort_congr (hv.proof_subst σ)
  | slet_congr _ _ ih₁ ih₂ => exact .slet_congr (ih₁ σ) (ih₂ σ)
  | arr_beta r v =>
    simpa only [LTm.subst, subst_subst₁] using LEqv.arr_beta (r.subst σ.lift) (v.subst σ)
  | arr_eta t =>
    simpa only [LTm.subst, wk_subst_lift, Tm.subst, Subst.lift, Tm.up] using
      LEqv.arr_eta (t.subst σ)
  | fst_pair t s => exact .fst_pair _ _
  | snd_pair t s => exact .snd_pair _ _
  | pair_eta t => exact .pair_eta _
  | top_eta t => exact .top_eta _
  | letpair_beta v w r =>
    simpa only [LTm.subst, Tm.subst, subst_subst₂] using
      LEqv.letpair_beta (v.subst σ) (w.subst σ) (r.subst σ.lift.lift)
  | letpair_eta v r =>
    simpa only [LTm.subst, subst_subst₁, subst_subst_pair] using
      LEqv.letpair_eta (v.subst σ) (r.subst σ.lift)
  | case_beta_l v r₁ r₂ =>
    simpa only [LTm.subst, Tm.subst, subst_subst₁] using
      LEqv.case_beta_l (v.subst σ) (r₁.subst σ.lift) (r₂.subst σ.lift)
  | case_beta_r v r₁ r₂ =>
    simpa only [LTm.subst, Tm.subst, subst_subst₁] using
      LEqv.case_beta_r (v.subst σ) (r₁.subst σ.lift) (r₂.subst σ.lift)
  | case_eta v r =>
    simpa only [LTm.subst, Tm.subst, subst_subst₁, subst_substTop, Subst.lift, Tm.up] using
      LEqv.case_eta (v.subst σ) (r.subst σ.lift)
  | zero_eta v r =>
    simpa only [LTm.subst, subst_subst₁] using LEqv.zero_eta (v.subst σ) (r.subst σ.lift)
  | let_beta v r =>
    simpa only [LTm.subst, subst_subst₁] using LEqv.let_beta (v.subst σ) (r.subst σ.lift)
  | slet_beta t u =>
    simpa only [LTm.subst, subst_ssubst] using LEqv.slet_beta (t.subst σ) (u.subst σ)
  | fix_beta s t =>
    simpa only [LTm.subst, subst_ssubst] using LEqv.fix_beta (s.subst σ) (t.subst σ)
  | fix_nat s u t =>
    simpa only [LTm.subst, subst_ssubst] using
      LEqv.fix_nat (s.subst σ) (u.subst σ) (t.subst σ)
  | fix_diag s t =>
    simpa only [LTm.subst, subst_ssubst] using LEqv.fix_diag (s.subst σ) (t.subst σ)
  | fix_unif s h t t' hp _ ih =>
    have prem := ih σ
    simp only [LTm.subst, subst_ssubst] at prem
    simpa only [LTm.subst, subst_ssubst] using
      LEqv.fix_unif (s.subst σ) (h.subst σ) (t.subst σ) (t'.subst σ) (hp.subst σ) prem

theorem proof_ssubst_left {u u' : LTm S Γ L P} (h : LEqv u u') (θ : Lbl S Γ L₀ L) :
    LEqv (u.ssubst θ) (u'.ssubst θ) := by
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
    simpa only [LTm.ssubst, ssubst_wk_subst₁] using LEqv.arr_beta (r.ssubst θ.wk) v
  | arr_eta t =>
    simpa only [LTm.ssubst, wk_ssubst] using LEqv.arr_eta (t.ssubst θ)
  | fst_pair t s => exact .fst_pair _ _
  | snd_pair t s => exact .snd_pair _ _
  | pair_eta t => exact .pair_eta _
  | top_eta t => exact .top_eta _
  | letpair_beta v w r =>
    simpa only [LTm.ssubst, ssubst_wk_subst₂] using LEqv.letpair_beta v w (r.ssubst θ.wk.wk)
  | letpair_eta v r =>
    simpa only [LTm.ssubst, ssubst_wk_subst₁, ssubst_wk_subst_pair] using
      LEqv.letpair_eta v (r.ssubst θ.wk)
  | case_beta_l v r₁ r₂ =>
    simpa only [LTm.ssubst, ssubst_wk_subst₁] using
      LEqv.case_beta_l v (r₁.ssubst θ.wk) (r₂.ssubst θ.wk)
  | case_beta_r v r₁ r₂ =>
    simpa only [LTm.ssubst, ssubst_wk_subst₁] using
      LEqv.case_beta_r v (r₁.ssubst θ.wk) (r₂.ssubst θ.wk)
  | case_eta v r =>
    simpa only [LTm.ssubst, ssubst_wk_subst₁, ssubst_wk_substTop] using
      LEqv.case_eta v (r.ssubst θ.wk)
  | zero_eta v r =>
    simpa only [LTm.ssubst, ssubst_wk_subst₁] using LEqv.zero_eta v (r.ssubst θ.wk)
  | let_beta v r =>
    simpa only [LTm.ssubst, ssubst_wk_subst₁] using LEqv.let_beta v (r.ssubst θ.wk)
  | slet_beta t u =>
    simpa only [LTm.ssubst, ssubst_ssubst] using LEqv.slet_beta (t.ssubst θ) u
  | fix_beta s t =>
    simpa only [LTm.ssubst, ssubst_ssubst] using LEqv.fix_beta (s.ssubst θ) t
  | fix_nat s u t =>
    simpa only [LTm.ssubst, ssubst_ssubst] using LEqv.fix_nat (s.ssubst θ) u t
  | fix_diag s t =>
    simpa only [LTm.ssubst, ssubst_ssubst] using LEqv.fix_diag (s.ssubst θ) t
  | fix_unif s h t t' hp hprem _ =>
    simpa only [LTm.ssubst, ssubst_ssubst] using LEqv.fix_unif (s.ssubst θ) h t t' hp hprem

theorem proof_subst_congr (e : LTm S Γ L P) {σ σ' : Subst Γ Δ} (h : VSubstEqv σ σ') :
    LEqv (e.subst σ) (e.subst σ') := by
  induction e generalizing Δ with
  | stoup => exact .refl _
  | fst t ih => exact .fst_congr (ih h)
  | snd t ih => exact .snd_congr (ih h)
  | pair t s iht ihs => exact .pair_congr (iht h) (ihs h)
  | top => exact .refl _
  | lam r ih => exact .lam_congr (ih h.proof_lift)
  | fix s t ihs iht => exact .fix_congr (ihs h) (iht h)
  | app t v ih => exact .app_congr (ih h) (VEqv.proof_subst_congr v h)
  | let_ v r ih => exact .let_congr (VEqv.proof_subst_congr v h) (ih h.proof_lift)
  | op f v r ih => exact .op_congr f (VEqv.proof_subst_congr v h) (ih h.proof_lift)
  | letpair v r ih => exact .letpair_congr (VEqv.proof_subst_congr v h) (ih h.proof_lift.proof_lift)
  | case v r₁ r₂ ih₁ ih₂ =>
    exact .case_congr (VEqv.proof_subst_congr v h) (ih₁ h.proof_lift) (ih₂ h.proof_lift)
  | abort v => exact .abort_congr (VEqv.proof_subst_congr v h)
  | slet t u iht ihu => exact .slet_congr (iht h) (ihu h)

end LEqv

end SSA
