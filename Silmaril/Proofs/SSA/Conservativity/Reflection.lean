module

public import Silmaril.SSA.Conservativity.Defs

public section

namespace SSA.Conservativity.Proofs

open Ref Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {b : Bool}

-- This interpretation is used only for reflection. It sends the extra nodes
-- to a closed loop so that it commutes with both kinds of substitution.
private def shadow : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} →
    CTm T Γ l p → LTm S Γ l p
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (shadow t)
  | _, _, _, .snd t => .snd (shadow t)
  | _, _, _, .pair t s => .pair (shadow t) (shadow s)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (shadow r)
  | _, _, _, .fix s t => .fix (shadow s) (shadow t)
  | _, _, _, .app t v => .app (shadow t) v
  | _, _, _, .let_ v r => .let_ v (shadow r)
  | _, _, _, .op f v r => .op f v (shadow r)
  | _, _, _, .letpair v r => .letpair v (shadow r)
  | _, _, _, .case v r s => .case v (shadow r) (shadow s)
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t u => .slet (shadow t) (shadow u)
  | _, _, .reg, _ => .app (.fix .top (.snd .stoup)) .unit

private theorem shadow_emb (u : LTm S Γ l p) : shadow (u.emb T) = u := by
  induction u <;> simp_all [LTm.emb, shadow]

private theorem shadow_ren {Δ : Ctx S} (u : CTm T Γ l p) (ρ : Ren Γ Δ) :
    shadow (u.ren ρ) = (shadow u).ren ρ := by
  induction u generalizing Δ <;> simp_all [CTm.ren, shadow, LTm.ren, Tm.ren]

private theorem shadow_subst {Δ : Ctx S} (u : CTm T Γ l p) (σ : Subst Γ Δ) :
    shadow (u.subst σ) = (shadow u).subst σ := by
  induction u generalizing Δ <;> simp_all [CTm.subst, shadow, LTm.subst, Tm.subst]

private theorem shadow_ssubst (u : CTm T Γ l p) (t : CTm T Γ k (.lab l)) :
    shadow (u.ssubst t) = (shadow u).ssubst (shadow t) := by
  induction u generalizing k <;> simp_all [CTm.ssubst, shadow, LTm.ssubst, shadow_ren]

private def Reflects : CJudg T 𝓔 → Prop
  | .eqReg _ _ r s _ => LEqv (shadow r) (shadow s)
  | .eqLab _ _ t u _ => LEqv (shadow t) (shadow u)
  | _ => True

private theorem zeroEq (v : Tm S .pure Γ .zero) (r : Reg S Γ l) : LEqv (.abort v) r := by
  simpa only [LTm.subst₁_wk] using LEqv.zero_eta v r.wk

private theorem reflects {j : CJudg T 𝓔} (d : CDerOn Sg 𝓔 Ax Structural j) : Reflects j := by
  induction d with
  | rewrite no | eqBot no | eqEx no | fixUnique no | law no => exact False.elim no
  | symmLab _ _ ih | symmReg _ _ ih => exact LEqv.symm ih
  | transLab _ _ _ ih ik | transReg _ _ _ ih ik => exact LEqv.trans ih ik
  | congFst _ _ ih => exact .fst_congr ih
  | congSnd _ _ ih => exact .snd_congr ih
  | congPair _ _ _ ih ik => exact .pair_congr ih ik
  | congFix _ _ _ ih ik => exact .fix_congr ih ik
  | congSletLab _ _ _ ih ik | congSletReg _ _ _ ih ik => exact .slet_congr ih ik
  | congLam _ _ _ ih => exact .lam_congr ih
  | congApp _ _ _ ih => exact .app_congr ih (.refl _)
  | congLet _ _ ih => exact .let_congr (.refl _) ih
  | congLetpair _ _ ih => exact .letpair_congr (.refl _) ih
  | congCase _ _ _ ih ik => exact .case_congr (.refl _) ih ik
  | congOp _ _ _ _ ih | congOpFresh _ _ _ _ _ ih => exact .op_congr _ (.refl _) ih
  | andBeta1 => exact .fst_pair _ _
  | andBeta2 => exact .snd_pair _ _
  | andEta => exact .pair_eta _
  | topEta => exact .top_eta _
  | zeroEta _ v => exact (zeroEq v _).symm.trans (zeroEq v _)
  | arrEta => simp only [Reflects, shadow, shadow_ren]; exact .arr_eta _
  | arrBeta => simp only [Reflects, shadow, shadow_subst]; exact .arr_beta _ _
  | letBeta => simp only [Reflects, shadow, shadow_subst]; exact .let_beta _ _
  | prodBeta => simp only [Reflects, shadow, shadow_subst]; exact .letpair_beta _ _ _
  | prodEta => simp only [Reflects, shadow, shadow_subst]; exact .letpair_eta _ _
  | sumBetaL => simp only [Reflects, shadow, shadow_subst]; exact .case_beta_l _ _ _
  | sumBetaR => simp only [Reflects, shadow, shadow_subst]; exact .case_beta_r _ _ _
  | sumEta => simp only [Reflects, shadow, shadow_subst]; exact .case_eta _ _
  | stoupBetaLab | stoupBetaReg =>
    simp only [Reflects, shadow, shadow_ssubst]
    exact .slet_beta _ _
  | fixBeta => simp only [Reflects, shadow, shadow_ssubst]; exact .fix_beta _ _
  | fixNat => simp only [Reflects, shadow, shadow_ssubst]; exact .fix_nat _ _ _
  | fixDiag => simp only [Reflects, shadow, shadow_ssubst]; exact .fix_diag _ _
  | _ => first | exact True.intro | exact LEqv.refl _ | assumption

theorem structural_reflects {u v : LTm S Γ l p} {L : LTyR T.parts Γ l} {M : Refinement T Γ p}
    (h : CDerOn Sg 𝓔 Ax Structural ((equation L u v M).judg b)) : LEqv u v := by
  have hx := reflects h
  cases p <;> simpa only [equation, CEqJ.judg, Reflects, shadow_emb] using hx

end SSA.Conservativity.Proofs
