module

public import Silmaril.SSA.Krishnaswami.Lex.Eqv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Eqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ Δ : Ctx S} {K K' L : Ctx S}

theorem proof_tr_ren (r : Rgn S Γ L) (ρ : Ren Γ Δ) : (r.ren ρ).tr = r.tr.ren ρ := by
  induction r generalizing Δ with
  | br x a => simp only [ren, tr, LTm.ren, proj_ren]
  | let_ a r ih =>
      simp only [ren, tr, Tm.C, Cren_ren, ren_Cren, ih, Ren.id_comp, Ren.comp_id]
  | letpair e r ih =>
      simp only [ren, tr, Tm.C, Cren_ren, ren_Cren, ih, Ren.id_comp, Ren.comp_id, LTm.ren,
        Tm.ren, Ren.lift, LTm.ren_ren, ← Ren.lift_comp, Ren.wk_comp_lift]
  | case e r s ihr ihs =>
      simp only [ren, tr, Tm.C, Cren_ren, ren_Cren, ihr, ihs, Ren.id_comp, Ren.comp_id,
        LTm.ren, Tm.ren, Ren.lift, LTm.ren_ren, ← Ren.lift_comp, Ren.wk_comp_lift]
  | wh N r W ihr ihW =>
      simp only [ren, tr, LTm.ren, cat_ren, whFix_ren, ihr, ihW]

theorem proof_tr_lren (r : Rgn S Γ K) (ρ : Ren K K') :
    LEqv (r.lren ρ).tr (r.tr.ssubst (rstr ρ .stoup)) := by
  induction r generalizing K' with
  | br x a =>
      simp only [lren, tr, LTm.ssubst, proj_ssubst]
      exact .app_congr (LEqv.proj_rstr ρ _ x).symm (.refl _)
  | let_ a r ih =>
      simp only [lren, tr, Tm.C, Cren_ssubst, LTm.wk, rstr_ren, LTm.ren]
      exact Cren_congr a _ (ih ρ)
  | @letpair ε Γ L A B e r ih =>
      simp only [lren, tr, Tm.C, Cren_ssubst, LTm.ssubst, LTm.wk, rstr_ren, LTm.ren]
      refine Cren_congr e _ (.letpair_congr (.refl _) ?_)
      have h := (ih ρ).ren (Ren.wk (A := .prod A B)).lift.lift
      simpa only [ren_ssubst, rstr_ren, LTm.ren] using h
  | @case ε Γ L A B e r s ihr ihs =>
      simp only [lren, tr, Tm.C, Cren_ssubst, LTm.ssubst, LTm.wk, rstr_ren, LTm.ren]
      refine Cren_congr e _ (.case_congr (.refl _) ?_ ?_)
      · have h := (ihr ρ).ren (Ren.wk (A := .sum A B)).lift
        simpa only [ren_ssubst, rstr_ren, LTm.ren] using h
      · have h := (ihs ρ).ren (Ren.wk (A := .sum A B)).lift
        simpa only [ren_ssubst, rstr_ren, LTm.ren] using h
  | @wh Γ L N r W ihr ihW =>
      refine LEqv.trans ?_ (LEqv.wh_ssubst (fun _ x => (W x).tr) r.tr (rstr ρ .stoup))
      simp only [lren, tr]
      refine .slet_congr (LEqv.cat_congr N (.refl _) (LEqv.whFix_congr fun A x => ?_)) ?_
      · refine (ihW x _).trans (LEqv.ssubst_right _ ?_)
        have h := (LEqv.rstr_appLift (Γ := Γ) (N := N) ρ).ren (Ren.wk (A := A))
        simpa only [LTm.wk, liftRcd_ren, rstr_ren, LTm.ren] using h
      · exact (ihr _).trans (LEqv.ssubst_right _ (LEqv.rstr_appLift ρ))

end Rgn

end SSA
