module

public import Silmaril.SSA.ConcurrentSyntax.Defs

/-!
# S9. Reflection through a total syntactic projection

Extends Neel Krishnaswami's *ssa-v2*, `notes/concurrent/theorems.md` §6.1.
See `docs/projects/compilers/ssa-concurrent-syntax.md` for scope and attribution.
-/

public section

namespace SSA.ConcurrentSyntax.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}

/-- A closed region independent of the stoup. This is only a retraction for
    reflecting equations. It has no role in executable erasure. -/
private def loop : Reg S Γ l :=
  .app (.fix .top (.snd .stoup)) .unit

private def project : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P → LTm S Γ l P
  | _, _, _, .stoup => .stoup
  | _, _, _, .top => .top
  | _, _, _, .fst t => .fst (project t)
  | _, _, _, .snd t => .snd (project t)
  | _, _, _, .pair t s => .pair (project t) (project s)
  | _, _, _, .lam r => .lam (project r)
  | _, _, _, .fix t s => .fix (project t) (project s)
  | _, _, _, .slet t u => .slet (project t) (project u)
  | _, _, _, .app t v => .app (project t) v
  | _, _, _, .let_ v r => .let_ v (project r)
  | _, _, _, .op f v r => .op f v (project r)
  | _, _, _, .letpair v r => .letpair v (project r)
  | _, _, _, .case v r s => .case v (project r) (project s)
  | _, _, _, .abort v => .abort v
  | _, _, .reg, _ => loop

private theorem project_emb (t : LTm S Γ l P) : project (t.emb T) = t := by
  induction t <;> simp_all [LTm.emb, project]

private theorem project_ren (t : CTm T Γ l P) (ρ : Ren Γ Δ) :
    project (t.ren ρ) = (project t).ren ρ := by
  induction t generalizing Δ <;> simp_all [project, CTm.ren, LTm.ren, loop, Tm.ren]

private theorem project_subst (t : CTm T Γ l P) (σ : Subst Γ Δ) :
    project (t.subst σ) = (project t).subst σ := by
  induction t generalizing Δ <;> simp_all [project, CTm.subst, LTm.subst, loop, Tm.subst]

private theorem project_ssubst (t : CTm T Γ l P) (θ : CTm T Γ k (.lab l)) :
    project (t.ssubst θ) = (project t).ssubst (project θ) := by
  induction t generalizing k <;> simp_all [project, CTm.ssubst, LTm.ssubst, loop, project_ren]

private def Reflects : CJudg T 𝓔 → Prop
  | .reg .. | .lab .. => True
  | .eqReg _ _ t u _ => LEqv (project t) (project u)
  | .eqLab _ _ t u _ => LEqv (project t) (project u)

private theorem zero_any (u : Tm S .pure Γ .zero) (r s : Reg S Γ l) : LEqv r s := by
  have e (t : Reg S Γ l) : LEqv (.abort u) t := by
    simpa only [LTm.subst₁_wk] using LEqv.zero_eta u t.wk
  exact .trans (.symm (e r)) (e s)

set_option maxHeartbeats 1200000 in
private theorem reflect_aux {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax structural j) : Reflects j := by
  induction h <;> try exact trivial
  all_goals try first
    | exact False.elim ‹False›
    | exact LEqv.refl _
    | assumption
  case symmReg h => exact LEqv.symm h
  case symmLab h => exact LEqv.symm h
  case transReg h g => exact LEqv.trans h g
  case transLab h g => exact LEqv.trans h g
  case congFst h => exact LEqv.fst_congr h
  case congSnd h => exact LEqv.snd_congr h
  case congPair h g => exact LEqv.pair_congr h g
  case congLam h => exact LEqv.lam_congr h
  case congFix h g => exact LEqv.fix_congr h g
  case congSletLab h g => exact LEqv.slet_congr h g
  case congSletReg h g => exact LEqv.slet_congr h g
  case congApp h => exact LEqv.app_congr h (.refl _)
  case congLet h => exact LEqv.let_congr (.refl _) h
  case congLetpair h => exact LEqv.letpair_congr (.refl _) h
  case congOp h => exact LEqv.op_congr _ (.refl _) h
  case congOpFresh h => exact LEqv.op_congr _ (.refl _) h
  case congCase h g => exact LEqv.case_congr (.refl _) h g
  case andBeta1 => exact LEqv.fst_pair _ _
  case andBeta2 => exact LEqv.snd_pair _ _
  case andEta => exact LEqv.pair_eta _
  case topEta => exact LEqv.top_eta _
  case zeroEta u _ _ _ _ => exact zero_any u _ _
  all_goals simp only [Reflects, project, project_ren, project_subst, project_ssubst]
  case arrEta => exact .arr_eta _
  case stoupBetaLab => exact .slet_beta _ _
  case stoupBetaReg => exact .slet_beta _ _
  case arrBeta => exact .arr_beta _ _
  case letBeta => exact .let_beta _ _
  case prodBeta => exact .letpair_beta _ _ _
  case prodEta => exact .letpair_eta _ _
  case sumBetaL => exact .case_beta_l _ _ _
  case sumBetaR => exact .case_beta_r _ _ _
  case sumEta => exact .case_eta _ _
  case fixBeta => exact .fix_beta _ _
  case fixNat => exact .fix_nat _ _ _
  case fixDiag => exact .fix_diag _ _

theorem reflect_region {r s : Reg S Γ l} {Q : CAssn T Γ} {b : Bool}
    (h : CDerOn Sg 𝓔 Ax structural (.eqReg b L (r.emb T) (s.emb T) Q)) : LEqv r s := by
  simpa only [Reflects, project_emb] using reflect_aux h

theorem reflect_label {t u : Lbl S Γ l k} {M : LTyR T.parts Γ k} {b : Bool}
    (h : CDerOn Sg 𝓔 Ax structural (.eqLab b L (t.emb T) (u.emb T) M)) : LEqv t u := by
  simpa only [Reflects, project_emb] using reflect_aux h

end SSA.ConcurrentSyntax.Proofs
