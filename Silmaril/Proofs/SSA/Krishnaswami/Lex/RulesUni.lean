module

public import Silmaril.SSA.Krishnaswami.Lex.RulesUni.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/RulesUni.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ Δ : Ctx S} {L : Ctx S} {A B : S.Ty}

theorem proof_tr_wh_jump (q : Rgn S Δ (A :: L)) (e : Tm S .pure (A :: Δ) B) :
    LEqv (wh [A] (q.lren (Ren.wk (A := B)).lift) (Blocks.one (br (.s .z) e))).tr
      (q.tr.ssubst (pair (fst stoup) (lam (app (snd stoup) e)))) := by
  refine (tr_wh _ _ _).trans (((tr_lren q _).ssubst_left _).trans ?_)
  rw [LTm.ssubst_ssubst, rstr_ssubst, LTm.stoup_ssubst]
  refine LEqv.ssubst_right _ ?_
  refine LEqv.pair_congr ((LEqv.rstr_congr Ren.wk (LEqv.fst_pair _ _)).trans
    (LEqv.rstr_id L (fst stoup))) ((LEqv.snd_pair _ _).trans ?_)
  refine (LEqv.proj_whFix (N := [A]) _ .z).trans (.lam_congr ?_)
  simp only [Blocks.one, tr, LTm.ssubst, LTm.wk, LTm.ren, cat, proj]
  exact .app_congr (.snd_congr (LEqv.fst_pair _ _)) (.refl _)

theorem proof_uni (e : Tm S .pure (A :: Γ) B) (s : Rgn S (B :: Γ) (B :: L))
    (t : Rgn S (A :: Γ) (A :: L)) (r : Rgn S Γ (A :: L))
    (h : Eqv (let_ e (s.ren Ren.wk.lift))
      (wh [A] (t.lren Ren.wk.lift) (Blocks.one (br (.s .z) (e.ren Ren.wk.lift))))) :
    Eqv (wh [B] (wh [A] (r.lren Ren.wk.lift) (Blocks.one (br (.s .z) e))) (Blocks.one s))
      (wh [A] r (Blocks.one t)) := by
  let ws : ∀ ⦃C : S.Ty⦄, Var [B] C → Reg S (C :: Γ) (lty ([B] ++ L)) :=
    fun _ x => (Blocks.one s x).tr
  let wt : ∀ ⦃C : S.Ty⦄, Var [A] C → Reg S (C :: Γ) (lty ([A] ++ L)) :=
    fun _ x => (Blocks.one t x).tr
  let hh : Lbl S Γ (lty [B]) (lty [A]) := pair top (lam (app (snd stoup) e))
  have hpure : hh.Pure := .pair .top (.lam (.app e (.snd .stoup)))
  -- the hypothesis, in λ_lab
  have h1 : LEqv (e.C (s.tr.ren Ren.wk.lift))
      (wh [A] (t.lren Ren.wk.lift) (Blocks.one (br (.s .z) (e.ren Ren.wk.lift)))).tr := by
    rw [← tr_ren]; exact h
  have h' : LEqv ((s.tr.ren Ren.wk.lift).subst₁ e)
      (t.tr.ssubst (pair (fst stoup) (lam (app (snd stoup) (e.ren Ren.wk.lift))))) :=
    (C_pure e _).symm.trans (h1.trans (proof_tr_wh_jump t _))
  -- fix-unif
  have hU : LEqv (whFix [A] wt) (hh.ssubst (whFix [B] ws)) := by
    refine LEqv.fix_unif stoup hh (whBody [A] wt) (whBody [B] ws) hpure ?_
    refine LEqv.rcd_ext [A] fun C x => ?_
    cases x with
    | s y => nomatch y
    | z =>
      refine (LEqv.proj_whBody_ssubst (N := [A]) wt _ _ .z).trans (LEqv.symm ?_)
      -- the component of `h[B_s/k]`
      have hs : LEqv (snd (whBody [B] ws)) (lam (s.tr.ssubst (cat [B] (fst stoup) (snd stoup)))) :=
        LEqv.proj_whBody (N := [B]) ws .z
      have e1 : LEqv (proj .z (hh.ssubst (whBody [B] ws)))
          (lam (((s.tr.ren Ren.wk.lift).subst₁ e).ssubst (cat [B] (fst stoup) (snd stoup)))) := by
        simp only [hh, LTm.ssubst, proj]
        refine (LEqv.snd_pair _ _).trans (.lam_congr ?_)
        refine (LEqv.app_congr (hs.wk (B := A)) (.refl e)).trans ?_
        refine (LEqv.arr_beta _ _).trans (.of_eq ?_)
        rw [← LTm.ssubst_wk_subst₁]
        simp only [LTm.wk, LTm.ren, ren_ssubst, cat_ren]
      refine e1.trans ((LEqv.lam_congr (h'.ssubst_left _)).trans (.lam_congr ?_))
      rw [LTm.ssubst_ssubst]
      refine LEqv.ssubst_right _ ?_
      simp only [hh, LTm.ssubst, LTm.wk, LTm.ren, cat]
      exact .pair_congr (LEqv.fst_pair _ _) (LEqv.trans
        (.lam_congr (.app_congr (LEqv.snd_pair _ _) (.refl _))) (LEqv.snd_pair _ _).symm)
  -- the two sides
  refine (tr_wh _ _ _).trans (LEqv.trans ?_ (tr_wh _ _ _).symm)
  refine ((proof_tr_wh_jump r e).ssubst_left _).trans ?_
  rw [LTm.ssubst_ssubst]
  refine LEqv.ssubst_right _ ?_
  simp only [LTm.ssubst, cat, LTm.wk, LTm.ren]
  refine .pair_congr (LEqv.fst_pair _ _) (LEqv.symm ((LEqv.snd_congr hU).trans ?_))
  simp only [hh, LTm.ssubst, LTm.wk]
  exact (LEqv.snd_pair _ _).trans
    (.lam_congr (.app_congr (LEqv.snd_pair _ _).symm (.refl _)))

end Rgn

end SSA
