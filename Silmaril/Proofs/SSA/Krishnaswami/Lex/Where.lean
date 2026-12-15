module

public import Silmaril.SSA.Krishnaswami.Lex.Where.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Where.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm

namespace LEqv

variable {Γ : Ctx S} {K N : Ctx S} {L₀ P : S.LTy}

theorem proof_whFix_nr (w₀ : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty K)) :
    LEqv (whFix N fun _ x => (w₀ x).ssubst (rstr (Ren.appR N) .stoup))
      (rcd N fun _ x => .lam (w₀ x)) :=
  eq_rcd N fun _ x => by
    refine (proj_whFix _ x).trans (.lam_congr ?_)
    rw [LTm.ssubst_ssubst, rstr_ssubst]
    simp only [LTm.stoup_ssubst, LTm.wk, cat_ren, LTm.ren]
    exact (ssubst_right _ (rstr_appR_cat _ _)).trans (.of_eq (LTm.ssubst_stoup _))

end LEqv

theorem Ren.proof_appLift_appL {K K' : Ctx S} (ρ : Ren K K') : {N : Ctx S} → {A : S.Ty} →
    (x : Var N A) → Ren.appLift N ρ x.appL = x.appL
  | _, _, .z => rfl
  | _, _, .s x => congrArg Var.s (Ren.proof_appLift_appL ρ x)

theorem Ren.proof_appLift_appR {K K' : Ctx S} (ρ : Ren K K') {A : S.Ty} : (N : Ctx S) →
    (x : Var K A) → Ren.appLift N ρ (Var.appR N x) = Var.appR N (ρ x)
  | [], _ => rfl
  | _ :: N, x => congrArg Var.s (Ren.proof_appLift_appR ρ N x)

theorem LTm.proof_liftRcd_ren {Γ Δ : Ctx S} {K K' : Ctx S} (N : Ctx S)
    (u : Lbl S Γ (lty K') (lty K)) (ρ : Ren Γ Δ) :
    (liftRcd N u).ren ρ = liftRcd N (u.ren ρ) := by
  simp only [liftRcd, cat_ren, ren_ssubst, rstr_ren, LTm.ren]

namespace LEqv

variable {Γ : Ctx S} {K K' N : Ctx S} {L₀ P : S.LTy}

theorem proof_liftRcd_ssubst_cat (u : Lbl S Γ (lty K') (lty K)) (a : Lbl S Γ L₀ (lty K'))
    (b : Lbl S Γ L₀ (lty N)) :
    LEqv ((liftRcd N u).ssubst (cat N a b)) (cat N (u.ssubst a) b) := by
  simp only [liftRcd, cat_ssubst, LTm.ssubst_ssubst, rstr_ssubst, LTm.stoup_ssubst]
  exact cat_congr N (ssubst_right u (rstr_appR_cat a b)) (rstr_appL_cat a b)

theorem proof_rstr_appLift (ρ : Ren K K') :
    LEqv (rstr (Ren.appLift N ρ) (.stoup : Lbl S Γ (lty (N ++ K')) _))
      (liftRcd N (rstr ρ .stoup)) :=
  eq_cat N
    (fun _ x => by
      refine (proj_rstr _ _ _).trans ?_
      rw [Ren.proof_appLift_appL]
      exact (proj_rstr Ren.appL _ x).symm)
    (fun _ x => by
      refine (proj_rstr _ _ _).trans ?_
      rw [Ren.proof_appLift_appR, rstr_ssubst, LTm.stoup_ssubst]
      exact ((proj_rstr ρ _ x).trans (proj_rstr (Ren.appR N) _ (ρ x))).symm)

theorem proof_proj_whBody (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K))) {A : S.Ty}
    (x : Var N A) :
    LEqv (proj x (whBody N w)) (.lam ((w x).ssubst (cat N (.fst .stoup) (.snd .stoup)))) :=
  (proj_rcd x _).trans (.lam_congr (LEqv.slet_beta _ _))

theorem proof_whFix_liftRcd (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K)))
    (u : Lbl S Γ (lty K') (lty K)) :
    LEqv (whFix N fun _ x => (w x).ssubst (liftRcd N u).wk) ((whFix N w).ssubst u) := by
  have hn := LEqv.fix_nat (.stoup : Lbl S Γ (lty K') _) u (whBody N w)
  rw [LTm.ssubst_stoup] at hn
  refine LEqv.trans (LEqv.fix_congr (.refl _) (rcd_ext N fun A x => ?_)) hn.symm
  refine (proof_proj_whBody _ x).trans ((proj_whBody_ssubst w _ _ x).trans (.lam_congr ?_)).symm
  rw [LTm.ssubst_ssubst]
  refine (ssubst_right _ ?_).symm
  have h := proof_liftRcd_ssubst_cat (N := N) (u.wk (B := A)) (.fst .stoup) (.snd .stoup)
  simpa only [LTm.wk, proof_liftRcd_ren, cat_ren, ren_ssubst, LTm.ren] using h

theorem proof_wh_ssubst (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K)))
    (r : Reg S Γ (lty (N ++ K))) (u : Lbl S Γ (lty K') (lty K)) :
    LEqv (.slet (cat N .stoup (whFix N fun _ x => (w x).ssubst (liftRcd N u).wk))
        (r.ssubst (liftRcd N u)))
      ((LTm.slet (cat N .stoup (whFix N w)) r).ssubst u) := by
  simp only [LTm.ssubst, cat_ssubst]
  refine (LEqv.slet_beta _ _).trans (LEqv.trans ?_ (LEqv.slet_beta _ _).symm)
  rw [LTm.ssubst_ssubst]
  refine ssubst_right r ((proof_liftRcd_ssubst_cat u _ _).trans ?_)
  rw [LTm.ssubst_stoup]
  exact cat_congr N (.refl _) (proof_whFix_liftRcd w u)

end LEqv

end SSA
