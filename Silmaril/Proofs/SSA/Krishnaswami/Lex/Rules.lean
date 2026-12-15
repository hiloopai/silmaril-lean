module

public import Silmaril.SSA.Krishnaswami.Lex.Rules.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Rules.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ : Ctx S} {L N : Ctx S} {A B C : S.Ty}

theorem proof_letpair_pair {ε : Eff} (a : Tm S ε Γ A) (b : Tm S ε Γ B) (r : Rgn S (B :: A :: Γ) L) :
    Eqv (letpair (Tm.pair a b) r) (let_ a (let_ (b.ren Ren.wk) r)) := by
  show LEqv ((Tm.pair a b).Cren (Ren.id Γ) (.letpair (.var .z) (r.tr.ren Ren.wk.lift.lift)))
    (a.Cren (Ren.id Γ) ((b.ren Ren.wk).Cren (Ren.id _) r.tr))
  rw [Cren_ren]
  simp only [Tm.Cren]
  exact Cren_congr a _ (Cren_congr b _ (LEqv.let_pair_letpair r.tr))

theorem proof_letpair_bind {ε : Eff} (e : Tm S ε Γ (.prod A B)) (r : Rgn S (B :: A :: Γ) L) :
    Eqv (letpair e r) (let_ e (letpair (.var (ε := ε) .z) (r.ren Ren.wk.lift.lift))) := by
  refine Cren_congr e _ (.of_eq ?_)
  have h : LTm.letpair (.var .z) (((r.ren Ren.wk.lift.lift).tr).ren Ren.wk.lift.lift) =
      (LTm.letpair (.var .z) (r.tr.ren (Ren.wk (A := .prod A B)).lift.lift)).wk₁
        (C := .prod A B) := by
    simp only [tr_ren, LTm.wk₁, LTm.ren, LTm.ren_ren, Tm.ren, Ren.lift]
    congr 2; ren_ext
  simp only [tr, Tm.C, Tm.Cren, Ren.id]
  rw [h, LTm.wk₁_subst₁_var]

theorem proof_case_bind {ε : Eff} (e : Tm S ε Γ (.sum A B)) (r : Rgn S (A :: Γ) L)
    (s : Rgn S (B :: Γ) L) :
    Eqv (case e r s)
      (let_ e (case (.var (ε := ε) .z) (r.ren Ren.wk.lift) (s.ren Ren.wk.lift))) := by
  refine Cren_congr e _ (.of_eq ?_)
  have h : LTm.case (.var .z) (((r.ren Ren.wk.lift).tr).ren Ren.wk.lift)
        (((s.ren Ren.wk.lift).tr).ren Ren.wk.lift) =
      (LTm.case (.var .z) (r.tr.ren (Ren.wk (A := .sum A B)).lift)
        (s.tr.ren (Ren.wk (A := .sum A B)).lift)).wk₁ (C := .sum A B) := by
    simp only [tr_ren, LTm.wk₁, LTm.ren, LTm.ren_ren, Tm.ren, Ren.lift]
    congr 2 <;> ren_ext
  simp only [tr, Tm.C, Tm.Cren, Ren.id]
  rw [h, LTm.wk₁_subst₁_var]

theorem proof_cfg_beta₁ (x : Var N A) (a : Tm S .pure Γ A) (W : Blocks S Γ L N) :
    Eqv (wh N (br x.appL a) W) (wh N (let_ a (W x)) W) := by
  refine (tr_wh _ _ _).trans (LEqv.trans ?_ (tr_wh _ _ _).symm)
  refine LEqv.trans ?_ ((C_pure a (W x).tr).ssubst_left _).symm
  rw [← LTm.ssubst_wk_subst₁]
  simp only [tr, LTm.ssubst, proj_ssubst]
  exact (LEqv.app_congr ((LEqv.proj_cat_appL x _ _).trans (LEqv.proj_whFix _ x)) (.refl a)).trans
    (LEqv.arr_beta _ _)

theorem proof_cfg_eta (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N) :
    Eqv (wh N r W) (r.lsubst (cfgs W)) := by
  refine (tr_wh _ _ _).trans (LEqv.trans (LEqv.ssubst_right _ ?_) (tr_lsubst r _).symm)
  refine LEqv.eq_rcd _ fun A κ => ?_
  refine LEqv.trans ?_ (LEqv.lam_congr (tr_wh _ _ _).symm)
  refine (LEqv.arr_eta _).symm.trans (.of_eq ?_)
  simp only [Rgn.tr, LTm.ssubst, proj_ssubst, tr_ren, LTm.wk, proj_ren,
    cat_ren, LTm.ren, whFix_ren]

end Rgn

end SSA
