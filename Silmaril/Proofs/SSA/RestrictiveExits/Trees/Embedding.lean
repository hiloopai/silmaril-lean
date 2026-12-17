module

public import Silmaril.Proofs.SSA.RestrictiveExits.Trees.Uniformity

/-! Full λ_lab equality on Krishnaswami's threaded syntax, before any erasure. -/

public section
namespace Silmaril.SSA.RestrictiveExits.Trees.Arguments
open _root_.SSA _root_.SSA.Ref
variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type} [NomSepAlg N W]
  {I : Ref.Model N S W} {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

theorem den_eq (T : ThrModel I) {u v : LTm S Γ l p} (h : LEqv u v) (γ : I.env Γ) :
    (u.emb T).den γ = (v.emb T).den γ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact (ih γ).symm
  | trans _ _ ih ik => exact (ih γ).trans (ik γ)
  | fst_congr | snd_congr | pair_congr | fix_congr | lam_congr =>
    simp only [LTm.emb, CTm.den, *]
  | app_congr _ e _ | let_congr e _ _ | op_congr _ e _ _ | letpair_congr e _ _
  | case_congr e _ _ _ _ | abort_congr e =>
    simp only [LTm.emb, CTm.den, e.val_eq I, *]
  | @slet_congr Γ l k p _ _ _ _ _ _ ih ik =>
    cases p <;> simp only [LTm.emb, CTm.den, ih, ik]
  | fst_pair | snd_pair => rfl
  | pair_eta => exact CTm.den_pair_eta _ γ
  | top_eta => exact CTm.den_top_eta _ _ γ
  | arr_eta t =>
    simp only [LTm.emb, LTm.wk, LTm.emb_ren]
    exact CTm.den_lam_eta _ γ
  | arr_beta | let_beta | letpair_beta | letpair_eta | case_beta_l | case_beta_r | case_eta =>
    simp only [LTm.emb, LTm.subst₁, LTm.subst₂, LTm.substTop, LTm.emb_subst]
    first
    | exact CTm.den_app_lam _ _ γ
    | exact CTm.den_let_beta _ _ γ
    | exact CTm.den_pair_beta _ _ _ γ
    | exact CTm.den_letpair_eta _ _ γ
    | exact CTm.den_case_inl _ _ _ γ
    | exact CTm.den_case_inr _ _ _ γ
    | exact CTm.den_case_eta _ _ γ
  | zero_eta v _ => exact (I.val v γ).elim
  | slet_beta | fix_beta | fix_nat | fix_diag =>
    simp only [LTm.emb, LTm.emb_ssubst]
    first
    | exact CTm.den_slet_beta _ _ γ
    | exact CTm.den_fix_beta _ _ γ
    | exact CTm.den_fix_nat _ _ _ γ
    | exact CTm.den_fix_diag _ _ γ
  | fix_unif s h t u hh _ ih =>
    have sq := ih γ
    simp only [LTm.emb, LTm.emb_ssubst] at sq ⊢
    exact fix_unif _ _ _ _ γ (pure_returns hh γ) sq

theorem plug_eq {T : ThrModel I} (C : CCtx T Γ l Δ k p) {r s : CTm T Γ l .reg}
    (h : ∀ γ, r.den γ = s.den γ) (δ : I.env Δ) : (C.plug r).den δ = (C.plug s).den δ := by
  induction C with
  | hole => exact h δ
  | @sletL _ _ _ p _ _ ih | @sletR _ _ _ p _ _ ih =>
    cases p <;> simp only [CCtx.plug, CTm.den, ih]
  | _ => simp only [CCtx.plug, CTm.den, *]

end Silmaril.SSA.RestrictiveExits.Trees.Arguments
