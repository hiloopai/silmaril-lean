module

public import Silmaril.SSA.AssertionPowerset.Specialization.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Spec.Proofs

open _root_.SSA
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S}
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {t s : LTm S Γ L P} {p q : C.Point L}

theorem plain_lab (a : Plain t s) : LEqv t s := by
  cases a with
  | arr_beta => exact .arr_beta ..
  | arr_eta => exact .arr_eta ..
  | fst_pair => exact .fst_pair ..
  | snd_pair => exact .snd_pair ..
  | pair_eta => exact .pair_eta ..
  | top_eta => exact .top_eta ..
  | letpair_beta => exact .letpair_beta ..
  | letpair_eta => exact .letpair_eta ..
  | case_beta_l => exact .case_beta_l ..
  | case_beta_r => exact .case_beta_r ..
  | case_eta => exact .case_eta ..
  | zero_eta => exact .zero_eta ..
  | let_beta => exact .let_beta ..
  | slet_beta => exact .slet_beta ..
  | fix_beta => exact .fix_beta ..
  | fix_nat => exact .fix_nat ..
  | fix_diag => exact .fix_diag ..

theorem step_eval (h : Step p q) : p.eval = q.eval := by
  cases h with
  | plain e => exact congrFun (congrFun (eval_eq (plain_lab e)) _) _
  | ren ρ t => exact eval_ren ρ t _ _
  | subst σ t => exact eval_subst σ t _ _
  | caseL v l r e | caseR v l r e => simp only [Point.eval, eval_case, e]; rfl
  | _ => rfl

theorem step_der (h : Step p q) (U : Set H) (Q : Post H (C.Exit L)) :
    p.der U Q ↔ q.der U Q := by
  unfold Point.der
  rw [der_iff, der_iff]
  change (U ⊆ p.eval.2 Q) ↔ (U ⊆ q.eval.2 Q)
  rw [step_eval h]

end Silmaril.SSA.AssertionPowerset.Spec.Proofs
