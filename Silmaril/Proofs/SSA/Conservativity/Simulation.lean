module

public import Silmaril.SSA.Conservativity.Sequential
import Silmaril.Proofs.SSA.Conservativity.Sequential
public import Silmaril.SSA.Conservativity.Choice

public section

namespace SSA.Conservativity.Sequential.Proofs

open Ref Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

-- Analogue of Krishnaswami's LAx.cder_reg and LAx.cder_lab for Ref.Der.
theorem ax_reg {L : LTyR I Γ l} {P : Assn I Γ} {r s : Reg S Γ l} {ε ε' : E.E Γ}
    (a : LAx r s) (hr : Der Sg E (.reg .part L (embed I r) P ε))
    (hs : Der Sg E (.reg .part L (embed I s) P ε')) :
    Der Sg E (.eqReg L (embed I r) (embed I s) P) := by
  cases a <;> simp only [embed, embed_subst, embed_ssubst] at hr hs ⊢
  case arr_beta => exact .arrBeta hr hs
  case letpair_beta => exact .prodBeta hr hs
  case letpair_eta => exact .prodEta hr hs
  case case_beta_l => exact .sumBetaL hr hs
  case case_beta_r => exact .sumBetaR hr hs
  case case_eta => exact .sumEta hr hs
  case zero_eta v r => exact .zeroEta v hr hs
  case let_beta => exact .letBeta hr hs
  case slet_beta => exact .stoupBetaReg hr hs

theorem ax_lab {L : LTyR I Γ l} {M : LTyR I Γ k} {t u : Lbl S Γ l k}
    (a : LAx t u) (ht : Der Sg E (.lab .part L (embed I t) M))
    (hu : Der Sg E (.lab .part L (embed I u) M)) :
    Der Sg E (.eqLab L (embed I t) (embed I u) M) := by
  cases a <;> simp only [embed, embed_ren, embed_ssubst] at ht hu ⊢
  case arr_eta => exact .arrEta ht hu
  case fst_pair => exact .andBeta1 ht hu
  case snd_pair => exact .andBeta2 ht hu
  case pair_eta => exact .andEta ht hu
  case top_eta => exact .topEta ht hu
  case slet_beta => exact .stoupBetaLab ht hu
  case fix_beta => exact .fixBeta ht hu
  case fix_nat => exact .fixNat ht hu
  case fix_diag => exact .fixDiag ht hu

private theorem ax_step (fp : FreePre Sg) (g : Grades E) {u v : LTm S Γ l p} (a : LAx u v) :
    Der Sg E (judgement E u v) := by
  cases p with
  | reg => exact ax_reg a (type_reg fp g _) (type_reg fp g _)
  | lab _ => exact ax_lab a (type_lab fp g _) (type_lab fp g _)

private theorem roundType (fp : FreePre Sg) (g : Grades E) {m : S.LTy}
    (t : Lbl S Γ (.prod k m) m) :
    Der Sg E (.lab .part ((LTyR.prod (exits I Γ Fx.none k) (exits I Γ Fx.none m)).set Fx.one)
      (embed I t) ((exits I Γ Fx.none m).set Fx.none)) := by
  simp only [LTyR.set, exits_set]
  exact .narrowLab (type_lab fp g t) (exits_sub Γ (.prod k m))

theorem lift (fp : FreePre Sg) (g : Grades E) {u v : LTm S Γ l p} (a : LEqv u v) :
    Der Sg E (judgement E u v) := by
  induction a with
  | @refl _ _ p u =>
    cases p with
    | reg => exact .reflReg (type_reg fp g u)
    | lab _ => exact .reflLab (type_lab fp g u)
  | @symm _ _ p _ _ _ ih =>
    cases p with
    | reg => exact .symmReg ih
    | lab _ => exact .symmLab ih
  | @trans _ _ p _ _ _ _ _ ih ik =>
    cases p with
    | reg => exact .transReg ih ik
    | lab _ => exact .transLab ih ik
  | fst_congr _ ih => exact .congFst ih
  | snd_congr _ ih => exact .congSnd ih
  | pair_congr _ _ ih ik => exact .congPair ih ik
  | fix_congr _ _ ih ik => exact .congFix ih ik
  | @slet_congr _ _ _ p _ _ _ _ _ _ ih ik =>
    cases p with
    | reg => exact .congSletReg ih ik
    | lab _ => exact .congSletLab ih ik
  | lam_congr _ ih =>
    simp only [judgement, ← exits_wk] at ih
    exact .congLam ih
  | app_congr _ hv ih => exact .congApp ih (hv.val_eq I)
  | let_congr hv _ ih =>
    simp only [judgement, ← exits_wk] at ih
    exact .congLet (hv.val_eq I) (.conseqEq ih fun _ _ _ => trivial)
  | letpair_congr hv _ ih =>
    simp only [judgement, ← exits_wk] at ih
    exact .congLetpair (hv.val_eq I) (.conseqEq ih fun _ _ _ => trivial)
  | case_congr hv _ _ ih ik =>
    simp only [judgement, ← exits_wk] at ih ik
    exact .congCase (hv.val_eq I) (.conseqEq ih fun _ _ _ => trivial) (.conseqEq ik fun _ _ _ => trivial)
  | @op_congr _ _ f v _ _ _ hv _ ih =>
    obtain ⟨e, he⟩ := fp f v
    simp only [judgement, ← exits_wk] at ih
    exact .conseqEq (.congOp e (hv.val_eq I) (.conseqEq ih fun _ _ _ => trivial)) (frame_pre he)
  | @abort_congr _ _ v w _ =>
    exact .zeroEta v (type_reg fp g (.abort v)) (type_reg fp g (.abort w))
  | @fix_unif Γ l k m n s h t t' hp _ ih =>
    have ht := type_lab fp g (.fix s t)
    have hu := type_lab fp g (h.ssubst (.fix s t'))
    simp only [judgement, embed_ssubst, embed] at ht hu ih ⊢
    refine .fixSim (φh := Fx.one) (Or.inl trivial) (roundType fp g t) (roundType fp g t') ?_ ht hu ih
    rw [exits_set, exits_set]
    exact pure_lab g hp
  | _ => apply ax_step fp g; rule_by_tag SSA.LAx

theorem choice_equal (E : EffAlg Choice.model) :
    Der Choice.specs E (judgement E Choice.computed Choice.literal) := by
  refine .congApp (.reflLab .stoup) ?_
  intro γ
  simp [Model.val, Choice.model]

end SSA.Conservativity.Sequential.Proofs
