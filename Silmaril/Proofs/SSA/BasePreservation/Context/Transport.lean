module

public import Silmaril.SSA.BasePreservation.Context.Defs

/-! Transport contextual contractions through ghost binders and regular typings. -/

public section

namespace SSA.BasePreservation.Proofs

open Nom Ref BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type}
  [NomSepAlg N W] {I : Model N S W} {Γ Δ : Ctx S} {l : S.LTy} {X : S.CTy}

theorem contract_subst {r s : RTm I Γ l X} (c : Contract r s) (σ : Subst Γ Δ) :
    Contract (r.subst σ) (s.subst σ) := by
  induction c generalizing Δ with
  | same => exact .same _
  | reg b =>
    cases b with
    | let_ => rw [subst_subst₁]; exact .reg (.let_ _ _)
    | prod => rw [subst_subst₂]; exact .reg (.prod _ _ _)
    | inl => rw [subst_subst₁]; exact .reg (.inl _ _ _)
    | inr => rw [subst_subst₁]; exact .reg (.inr _ _ _)
    | slet => rw [ssubst_subst]; exact .reg (.slet _ _)
  | lab b =>
    cases b with
    | fst => exact .lab (.fst _ _)
    | snd => exact .lab (.snd _ _)
    | slet => rw [ssubst_subst]; exact .lab (.slet _ _)
    | fix => rw [ssubst_subst]; exact .lab (.fix _ _)
  | arrow => rw [subst_subst₁]; exact .arrow _ _
  | fst _ ih => exact .fst (ih _)
  | snd _ ih => exact .snd (ih _)
  | pair _ _ ih ih' => exact .pair (ih _) (ih' _)
  | lam _ ih => exact .lam (ih _)
  | fix _ _ ih ih' => exact .fix (ih _) (ih' _)
  | slet _ _ ih ih' => exact .slet (ih _) (ih' _)
  | app _ _ ih => exact .app _ (ih _)
  | let_ _ _ ih => exact .let_ _ (ih _)
  | letpair _ _ ih => exact .letpair _ (ih _)
  | case _ _ _ ih ih' => exact .case _ (ih _) (ih' _)
  | op _ _ _ ih => exact .op _ _ (ih _)
  | inhale _ _ ih => exact .inhale _ (ih _)
  | exhale _ _ ih => exact .exhale _ (ih _)
  | observe _ _ ih => exact .observe _ (ih _)
  | new _ ih => exact .new (ih _)
  | par _ _ _ ih => exact .par _ _ (ih _)

theorem contract_wk {r s : RTm I Γ l X} (c : Contract r s) (A : S.Ty) :
    Contract (r.wk (A := A)) s.wk := by
  rw [wk_eq_subst, wk_eq_subst]
  exact contract_subst c _

variable {E : EffAlg I} {T : Specs I}

private def Targets (T : Specs I) : Judg I E → Prop
  | .reg m L r P ε => ∀ s, Contract r s → Der T E (.reg m L s P ε)
  | .lab m L t M => ∀ u, Contract t u → Der T E (.lab m L u M)
  | .eqReg .. | .eqLab .. => True

private theorem targets (h : Structural E) (a : ArrowBounds E)
    (he : ∀ {Γ} (P : Assn I Γ) (d e : E.E Γ), (E.fx d).le (E.fx e) → E.le P d e)
    {j : Judg I E} (d : On T E Regular j) : Targets T j := by
  have orig := d
  induction d
  all_goals try exact trivial
  case roInv => exact ((show Regular .roInv by assumption).1 rfl).elim
  case eqEffectReg => exact ((show Regular .eqEffectReg by assumption).2.1 rfl).elim
  case eqEffectLab => exact ((show Regular .eqEffectLab by assumption).2.2 rfl).elim
  all_goals intro u c
  case subLab sub ih => exact .subLab (ih (by assumption) _ c) sub
  case narrowLab sub ih => exact .narrowLab (ih (by assumption) _ c) sub
  case narrowReg sub ih => exact .narrowReg (ih (by assumption) _ c) sub
  case conseq sub ih => exact .conseq (ih (by assumption) _ c) sub
  case subEffectReg sub ih => exact .subEffectReg (ih (by assumption) _ c) sub
  case frameLab F ih => exact .frameLab (ih (by assumption) _ c) F
  case frameReg F ih => exact .frameReg (ih (by assumption) _ c) F
  case thenReg g ih => exact .thenReg (ih (by assumption) _ c) g
  case thenLab g ih => exact .thenLab (ih (by assumption) _ c) g
  case forgetReg ih => exact .forgetReg (ih (by assumption) _ c)
  case forgetLab ih => exact .forgetLab (ih (by assumption) _ c)
  case meet ih ih' => exact .meet (ih (by assumption) _ c) (ih' (by assumption) _ c)
  case or ih ih' => exact .or (ih (by assumption) _ c) (ih' (by assumption) _ c)
  case exReg ih => exact .exReg (ih (by assumption) _ (contract_wk c _))
  case exLab ih => exact .exLab (ih (by assumption) _ (contract_wk c _))
  case bot => exact .bot
  all_goals cases c
  all_goals try first
    | exact toDer orig
    | exact reg_beta h (by assumption) orig
    | exact lab_beta h (by assumption) orig
    | exact arr_beta_exact h a (fun q => he _ q _) orig
  case fst.fst d ih _ c => exact .fst (ih d _ c)
  case snd.snd d ih _ c => exact .snd (ih d _ c)
  case lam.lam d ih _ c => exact .lam (ih d _ c)
  case pair.pair d e i j _ _ b c => exact .pair (i d _ b) (j e _ c)
  case fix.fix d e i j _ _ b c => exact .fix (i d _ b) (j e _ c)
  case fixTotal.fix ρ hρ wf d e i j _ _ b c => exact .fixTotal ρ hρ wf (i d _ b) (j e _ (contract_wk c _))
  case sletReg.slet d e i j _ _ b c => exact .sletReg (i d _ b) (j e _ c)
  case sletLab.slet d e i j _ _ b c => exact .sletLab (i d _ b) (j e _ c)
  case app.app d v hv ih _ c => exact .app (ih d _ c) v hv
  case let_.let_ d ih _ c => exact .let_ (ih d _ c)
  case letpair.letpair d ih _ c => exact .letpair (ih d _ c)
  case case.case d e i j _ _ b c => exact .case (i d _ b) (j e _ c)
  case op.op d ih _ c => exact .op _ _ (ih d _ c)
  case opFresh.op hf d ih _ c => exact .opFresh _ _ hf (ih d _ c)
  case inhale.inhale d ih _ c => exact .inhale (ih d _ c)
  case inhaleTotal.inhale ha d ih _ c => exact .inhaleTotal ha (ih d _ c)
  case exhale.exhale e hd d ih _ c => exact .exhale e hd (ih d _ c)
  case observe.observe e hd d ih _ c => exact .observe e hd (ih d _ c)
  case new.new d ih _ c => exact .new (ih d _ c)
  case par.par d e ht hu g _ _ ih _ c => exact .par (toDer d) (toDer e) ht hu (ih g _ c)
  case newInhaleTotal.new ha d ih _ c =>
    cases c with
    | same => exact toDer orig
    | reg b => cases b
    | inhale _ c => exact .newInhaleTotal ha (ih d _ c)
  case refillTotal.exhale e hd ha d ih _ c =>
    cases c with
    | same => exact toDer orig
    | reg b => cases b
    | inhale _ c => exact .refillTotal e hd ha (ih d _ c)

variable {m : Mode} {L : LTyR I Γ l} {P : Assn I Γ} {ε : E.E Γ} {k : S.LTy} {M : LTyR I Γ k}

theorem contract_reg (h : Structural E) (a : ArrowBounds E)
    (he : ∀ {Δ} (Q : Assn I Δ) (d e : E.E Δ), (E.fx d).le (E.fx e) → E.le Q d e)
    {r s : RTm I Γ l .reg} (c : Contract r s)
    (d : On T E Regular (.reg m L r P ε)) : Der T E (.reg m L s P ε) :=
  targets h a he d s c

theorem contract_lab (h : Structural E) (a : ArrowBounds E)
    (he : ∀ {Δ} (Q : Assn I Δ) (d e : E.E Δ), (E.fx d).le (E.fx e) → E.le Q d e)
    {t u : RTm I Γ l (.lab k)} (c : Contract t u)
    (d : On T E Regular (.lab m L t M)) : Der T E (.lab m L u M) :=
  targets h a he d u c

end SSA.BasePreservation.Proofs
