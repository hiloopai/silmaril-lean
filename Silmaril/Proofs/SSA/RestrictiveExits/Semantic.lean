module

public import Silmaril.Proofs.SSA.RestrictiveExits.Transform

/-! # The Conway equations preserve the calculated precondition -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

variable {Sg : Specs I} {B : S.Ty}

theorem wp_equal {u v : LTm S Γ l p} (eq : ConcurrentSyntax.BasicEq u v) (γ : I.env Γ)
    (Q : Family T (I.lab l)) : wp Sg B (u.emb T) γ Q = wp Sg B (v.emb T) γ Q := by
  induction eq with
  | fix_unif bad => exact (bad rfl).elim
  | refl => rfl
  | symm _ _ ih => exact (ih γ Q).symm
  | trans _ _ _ ih ik => exact (ih γ Q).trans (ik γ Q)
  | fst_congr _ _ ih | snd_congr _ _ ih | lam_congr _ _ ih =>
    simp only [LTm.emb, wp, ih]
  | pair_congr _ _ _ ih ik | fix_congr _ _ _ ih ik | slet_congr _ _ _ ih ik =>
    simp only [LTm.emb, wp, ih, ik]
  | app_congr _ _ hv ih | let_congr _ hv _ ih | letpair_congr _ hv _ ih | op_congr _ _ hv _ ih =>
    simp only [LTm.emb, wp, ih, hv.val_eq I γ]
  | case_congr _ hv _ _ ih ik => simp only [LTm.emb, wp, ih, ik, hv.val_eq I γ]
  | @abort_congr _ _ _ v => exact (I.val v γ).elim
  | fst_pair | snd_pair => rfl
  | pair_eta => funext e; cases e <;> rfl
  | top_eta => funext e; cases e
  | arr_eta =>
    funext x
    simp only [LTm.emb, wp, LTm.wk, LTm.emb_ren, wp_ren, Model.renEnv_wk]
    rw [I.val_var]; rfl
  | slet_beta => rw [LTm.emb_ssubst, wp_ssubst]; rfl
  | fix_beta _ s t =>
    simp only [LTm.emb_ssubst, wp_ssubst, LTm.emb, wp]
    exact unroll (fun _ _ h => mono (t.emb T) γ (sum_le le_rfl h))
  | fix_nat =>
    simp only [LTm.emb_ssubst, wp_ssubst, LTm.emb, wp]
    rfl
  | fix_diag _ s t =>
    simp only [LTm.emb_ssubst, wp_ssubst, LTm.emb, wp]
    exact diagonal _ (fun _ _ _ _ h k => mono (t.emb T) γ (sum_le (sum_le le_rfl h) k))
  | zero_eta _ v => exact (I.val v γ).elim
  | let_beta | arr_beta | letpair_beta =>
    simp only [LTm.emb, wp, LTm.subst₁, LTm.subst₂, LTm.emb_subst, wp_subst,
      Model.substEnv_cons, Model.substEnv_id, Model.val]
  | case_beta_l | case_beta_r =>
    simp only [LTm.emb, wp, LTm.subst₁, LTm.emb_subst, wp_subst,
      Model.substEnv_cons, Model.substEnv_id, Model.val]
    rfl
  | letpair_eta =>
    simp only [LTm.emb, wp, LTm.subst₁, LTm.emb_subst, wp_subst, Subst.pair,
      Model.substEnv_cons, Model.substEnv_id, Model.val]
    rw [I.substEnv_wk₂]; rfl
  | case_eta _ v =>
    simp only [LTm.emb, wp, LTm.subst₁, LTm.substTop, LTm.emb_subst, wp_subst,
      Model.substEnv_cons, Model.substEnv_wk, Model.substEnv_id, Model.val]
    cases I.val v γ <;> rfl

end Silmaril.SSA.RestrictiveExits.Proofs
