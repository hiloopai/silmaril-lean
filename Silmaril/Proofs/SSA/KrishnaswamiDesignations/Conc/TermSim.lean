module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.TermSim.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/TermSim.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩}

namespace CTm.Sim

theorem proof_refl : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → (r : CTm T Γ ξ l P) → Sim r
    r
  | _, _, _, _, .stoup => .stoup
  | _, _, _, _, .fst t => .fst (proof_refl t)
  | _, _, _, _, .snd t => .snd (proof_refl t)
  | _, _, _, _, .pair t s => .pair (proof_refl t) (proof_refl s)
  | _, _, _, _, .top => .top
  | _, _, _, _, .lam r => .lam (proof_refl r)
  | _, _, _, _, .fix s t => .fix (proof_refl s) (proof_refl t)
  | _, _, _, _, .app t _ => .app (proof_refl t) (fun _ => rfl)
  | _, _, _, _, .let_ _ r => .let_ (fun _ => rfl) (proof_refl r)
  | _, _, _, _, .op f _ r => .op f (fun _ => rfl) (proof_refl r)
  | _, _, _, _, .letpair _ r => .letpair (fun _ => rfl) (proof_refl r)
  | _, _, _, _, .case _ r₁ r₂ => .case (fun _ => rfl) (proof_refl r₁) (proof_refl r₂)
  | _, _, _, _, .abort _ => .abort (fun _ => rfl)
  | _, _, _, _, .slet t u => .slet (proof_refl t) (proof_refl u)
  | _, _, _, _, .observe A _ r => .observe A rfl (proof_refl r)
  | _, _, _, _, .fork _ _ c r => .fork rfl rfl (proof_refl c) (proof_refl r)
  | _, _, _, _, .join _ r => .join (fun _ => rfl) (proof_refl r)
  | _, _, _, _, .detach _ r => .detach (fun _ => rfl) (proof_refl r)
  | _, _, _, _, .newlock _ r => .newlock rfl (proof_refl r)
  | _, _, _, _, .acquire _ r => .acquire (fun _ => rfl) (proof_refl r)
  | _, _, _, _, .release _ r => .release (fun _ => rfl) (proof_refl r)
  | _, _, _, _, .destroy _ r => .destroy (fun _ => rfl) (proof_refl r)

theorem proof_subst {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {r r' : CTm T Γ ξ l P} (h : Sim r r')
    :
    ∀ {Δ : Ctx S} {ζ : Comp Δ} {σ σ' : MSubst ξ ζ}, I.substEnv σ.all = I.substEnv σ'.all →
      Sim (r.subst σ) (r'.subst σ') := by
  induction h with
  | stoup  =>
    intro Δ ζ σ σ' hσ
    exact .stoup
  | fst _ iht =>
    intro Δ ζ σ σ' hσ
    exact .fst (iht hσ)
  | snd _ iht =>
    intro Δ ζ σ σ' hσ
    exact .snd (iht hσ)
  | pair _ _ iht ihs =>
    intro Δ ζ σ σ' hσ
    exact .pair (iht hσ) (ihs hσ)
  | top  =>
    intro Δ ζ σ σ' hσ
    exact .top
  | lam _ ihr =>
    intro Δ ζ σ σ' hσ
    exact .lam (ihr (Interpretation.substEnv_lift_congr hσ))
  | fix _ _ ihs iht =>
    intro Δ ζ σ σ' hσ
    exact .fix (ihs hσ) (iht hσ)
  | app _ hv iht =>
    intro Δ ζ σ σ' hσ
    exact .app (iht hσ) (fun δ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ,
        hv])
  | let_ hv _ ihr =>
    intro Δ ζ σ σ' hσ
    exact .let_ (fun δ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ, hv])
        (ihr (Interpretation.substEnv_lift_congr hσ))
  | op f hv _ ihr =>
    intro Δ ζ σ σ' hσ
    exact .op f (fun δ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ, hv])
        (ihr (Interpretation.substEnv_lift_congr hσ))
  | letpair hv _ ihr =>
    intro Δ ζ σ σ' hσ
    exact .letpair (fun δ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ, hv])
        (ihr (Interpretation.substEnv_lift_congr (Interpretation.substEnv_lift_congr hσ)))
  | case hv _ _ ihr₁ ihr₂ =>
    intro Δ ζ σ σ' hσ
    exact .case (fun δ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ, hv])
        (ihr₁ (Interpretation.substEnv_lift_congr hσ))
        (ihr₂ (Interpretation.substEnv_lift_congr hσ))
  | abort hv =>
    intro Δ ζ σ σ' hσ
    exact .abort (fun δ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ, hv])
  | slet _ _ iht ihu =>
    intro Δ ζ σ σ' hσ
    exact .slet (iht hσ) (ihu hσ)
  | observe A eQ _ ihr =>
    intro Δ ζ σ σ' hσ
    exact .observe A (by rw [eQ]; exact Assn.substS_congr _ (Interpretation.substEnv_lift_congr hσ)) (ihr (Interpretation.substEnv_lift_congr hσ))
  | fork eP eQ _ _ ihc ihr =>
    intro Δ ζ σ σ' hσ
    exact .fork (by rw [eP]; exact FmlIn.subst_congr _ hσ) (by rw [eQ]; exact FmlIn.subst_congr _ hσ) (ihc hσ) (ihr (Interpretation.substEnv_lift_congr hσ))
  | join hv _ ihr =>
    intro Δ ζ σ σ' hσ
    exact .join (fun δ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ, hv])
        (ihr hσ)
  | detach hv _ ihr =>
    intro Δ ζ σ σ' hσ
    exact .detach (fun δ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ, hv])
        (ihr hσ)
  | newlock eR _ ihr =>
    intro Δ ζ σ σ' hσ
    exact .newlock (by rw [eR]; exact FmlIn.subst_congr _ hσ)
      (ihr (Interpretation.substEnv_lift_congr hσ))
  | acquire hv _ ihr =>
    intro Δ ζ σ σ' hσ
    exact .acquire (fun δ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ, hv])
        (ihr hσ)
  | release hv _ ihr =>
    intro Δ ζ σ σ' hσ
    exact .release (fun δ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ, hv])
        (ihr hσ)
  | destroy hv _ ihr =>
    intro Δ ζ σ σ' hσ
    exact .destroy (fun δ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ, hv])
        (ihr hσ)

end CTm.Sim

end Ref

end SSA.Designated
