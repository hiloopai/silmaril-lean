module

public import Silmaril.SSA.Krishnaswami.Lex.Bekic.Thms
public import Silmaril.SSA.Krishnaswami.Lex.Eqv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/WhereEqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm Tm

theorem Var.proof_appCases_appL {L : Ctx S} {A : S.Ty} : {N : Ctx S} →
    {motive : Var (N ++ L) A → Sort _} → (l : ∀ x : Var N A, motive x.appL) →
    (r : ∀ x : Var L A, motive (Var.appR N x)) → (x : Var N A) →
    Var.appCases N l r x.appL = l x
  | _ :: _, _, _, _, .z => rfl
  | _ :: N, motive, l, r, .s x =>
      Var.proof_appCases_appL (N := N) (motive := fun y => motive (.s y)) (fun x => l (.s x))
        (fun x => r x) x

theorem Var.proof_appCases_appR {L : Ctx S} {A : S.Ty} : (N : Ctx S) →
    {motive : Var (N ++ L) A → Sort _} → (l : ∀ x : Var N A, motive x.appL) →
    (r : ∀ x : Var L A, motive (Var.appR N x)) → (x : Var L A) →
    Var.appCases N l r (Var.appR N x) = r x
  | [], _, _, _, _ => rfl
  | _ :: N, motive, l, r, x =>
      Var.proof_appCases_appR N (motive := fun y => motive (.s y)) (fun x => l (.s x)) (fun x => r x) x

namespace Rgn

variable {Γ : Ctx S} {L N N₁ N₂ : Ctx S}

theorem proof_tr_wh (N : Ctx S) (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N) :
    LEqv (wh N r W).tr (r.tr.ssubst (cat N .stoup (whFix N fun _ x => (W x).tr))) :=
  LEqv.slet_beta _ _

theorem proof_wh_bekic (r : Rgn S Γ (N₂ ++ (N₁ ++ L)))
    (W₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L)))
    (W₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L))) :
    Eqv
      (wh (N₂ ++ N₁) (r.lren (Ren.assocInv N₂)) fun A z =>
        Var.appCases N₂ (motive := fun _ => Rgn S (A :: Γ) ((N₂ ++ N₁) ++ L))
          (fun y => (W₂ y).lren (Ren.assocInv N₂)) (fun x => (W₁ x).lren (Ren.assocInv N₂)) z)
      (wh N₁ (wh N₂ r W₂) fun _ x => wh N₂ (W₁ x) fun _ y => (W₂ y).ren Ren.wk.lift) := by
  let F₂ : Lbl S Γ (lty (N₁ ++ L)) (lty N₂) := whFix N₂ fun _ y => (W₂ y).tr
  let F₁ : Lbl S Γ (lty L) (lty N₁) :=
    whFix N₁ fun _ x => (W₁ x).tr.ssubst (cat N₂ .stoup F₂).wk
  have hF := LEqv.whFix_bekic (fun _ x => (W₁ x).tr) (fun _ y => (W₂ y).tr)
    (fun A z => (Var.appCases N₂ (motive := fun _ => Rgn S (A :: Γ) ((N₂ ++ N₁) ++ L))
      (fun y => (W₂ y).lren (Ren.assocInv N₂)) (fun x => (W₁ x).lren (Ren.assocInv N₂)) z).tr)
    (fun _ y => by rw [Var.proof_appCases_appL]; exact tr_lren _ _)
    (fun _ x => by rw [Var.proof_appCases_appR]; exact tr_lren _ _)
  refine LEqv.trans (u' := r.tr.ssubst (cat N₂ (cat N₁ .stoup F₁) (F₂.ssubst (cat N₁ .stoup F₁))))
    ?_ (LEqv.symm ?_)
  · refine (proof_tr_wh _ _ _).trans (((tr_lren r _).ssubst_left _).trans ?_)
    rw [LTm.ssubst_ssubst, rstr_ssubst, LTm.stoup_ssubst]
    exact LEqv.ssubst_right _ ((LEqv.rstr_congr _ (LEqv.cat_congr _ (.refl _) hF)).trans
      (LEqv.rstr_assocInv_cat _ _ N₂ _))
  · have hF₁ : LEqv (whFix N₁ fun _ x => (wh N₂ (W₁ x) fun _ y => (W₂ y).ren Ren.wk.lift).tr)
        F₁ :=
      LEqv.whFix_congr fun A x => by
        refine (proof_tr_wh _ _ _).trans (LEqv.ssubst_right _ (.of_eq ?_))
        simp only [F₂, tr_ren, LTm.wk, cat_ren, LTm.ren, whFix_ren]
    have hΘ := LEqv.cat_congr N₁ (LEqv.refl (.stoup : Lbl S Γ (lty L) _)) hF₁
    refine (proof_tr_wh _ _ _).trans (((proof_tr_wh N₂ r W₂).ssubst_left _).trans ?_)
    rw [LTm.ssubst_ssubst, cat_ssubst, LTm.stoup_ssubst]
    exact LEqv.ssubst_right _ (LEqv.cat_congr N₂ hΘ (LEqv.ssubst_right F₂ hΘ))

end Rgn

end SSA
