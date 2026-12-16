module

public import Silmaril.SSA.SSAParameters.Invariant.Defs

/-! The multi-block argument follows Krishnaswami's derivation of uni for one block. -/

public section

namespace SSA.Parameters.Proofs

open LTm

variable {S : Sig} {Γ L N M : Ctx S} {K : S.LTy} (e : Encoding S Γ N M)

private def code : Lbl S Γ (lty M) (lty N) :=
  rcd N fun _ x => .lam (.app (proj (e x).2.1 .stoup) (e x).2.2)

private theorem pure_code : (code e).Pure :=
  Pure.rcd _ fun _ _ => .lam (.app _ (Pure.proj _ .stoup))

private theorem compose (s : Lbl S Γ K (lty L)) (t : Lbl S Γ K (lty M)) :
    LEqv (e.jumps.tr.ssubst (cat M s t)) (cat N s ((code e).ssubst t)) := by
  refine ((Rgn.LSubst.tr_ext M e.send).ssubst_left _).trans ?_
  rw [cat_ssubst, rstr_ssubst, stoup_ssubst]
  refine LEqv.cat_congr N (LEqv.rstr_appR_cat s t) ?_
  rw [code, rcd_ssubst, rcd_ssubst]
  refine LEqv.rcd_congr _ fun _ x => ?_
  simp only [Encoding.send, Rgn.tr, LTm.ssubst, proj_ssubst, wk, cat_ren]
  exact .lam_congr (.app_congr (LEqv.proj_cat_appL _ _ _) (.refl _))

private abbrev bodies (W : Blocks S Γ L M) :=
  fun ⦃A : S.Ty⦄ (x : Var M A) => (W x).tr

private theorem component (W : Blocks S Γ L M) {A : S.Ty} (x : Var N A) :
    LEqv (proj x ((code e).ssubst (whBody M (bodies W))))
      (.lam ((e.enter W x).tr.ssubst (cat M (.fst .stoup) (.snd .stoup)))) := by
  rw [code, rcd_ssubst]
  refine (LEqv.proj_rcd _ _).trans (.lam_congr ?_)
  simp only [LTm.ssubst, proj_ssubst, wk, ← proj_ren]
  refine (LEqv.app_congr (LEqv.proj_whBody (bodies W) (e x).2.1).wk (.refl _)).trans ?_
  rw [Encoding.enter, Rgn.tr, Rgn.tr_ren]
  refine (LEqv.arr_beta _ _).trans (LEqv.trans (.of_eq ?_) ((Tm.C_pure _ _).ssubst_left _).symm)
  rw [← LTm.ssubst_wk_subst₁]
  simp only [LTm.wk, LTm.ren, ren_ssubst, cat_ren, bodies]

private theorem fixes (V : Blocks S Γ L N) (W : Blocks S Γ L M)
    (h : ∀ ⦃A⦄ (x : Var N A), Rgn.Eqv (e.enter W x) ((V x).lsubst e.jumps.wk)) :
    LEqv (whFix N (bodies V)) ((code e).ssubst (whFix M (bodies W))) := by
  refine LEqv.whFix_pres _ _ (pure_code e) _ fun A x => ?_
  refine (component e W x).trans (.lam_congr ?_)
  refine ((LEqv.trans (h x) (Rgn.tr_lsubst _ _)).ssubst_left _).trans ?_
  rw [Rgn.LSubst.tr_wk, LTm.ssubst_ssubst]
  refine LEqv.ssubst_right _ ?_
  have hh := (compose (L := L) e (.fst .stoup) (.snd .stoup)).wk (B := A)
  simpa only [wk, ren_ssubst, cat_ren, LTm.ren] using hh

theorem specialize (V : Blocks S Γ L N) (W : Blocks S Γ L M)
    (s : Rgn S Γ (N ++ L)) (r : Rgn S Γ (M ++ L))
    (entry : Rgn.Eqv r (s.lsubst e.jumps))
    (step : ∀ ⦃A⦄ (x : Var N A), Rgn.Eqv (e.enter W x) ((V x).lsubst e.jumps.wk)) :
    Rgn.Eqv (.wh M r W) (.wh N s V) := by
  refine (Rgn.tr_wh M r W).trans (LEqv.trans ?_ (Rgn.tr_wh N s V).symm)
  refine ((LEqv.trans entry (Rgn.tr_lsubst s _)).ssubst_left _).trans ?_
  rw [LTm.ssubst_ssubst]
  exact LEqv.ssubst_right _ ((compose e _ _).trans
    (LEqv.cat_congr N (.refl _) (fixes e V W step).symm))

end SSA.Parameters.Proofs
