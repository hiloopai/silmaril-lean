module

public import Silmaril.Proofs.SSA.HavocResponse.Table
public import Silmaril.SSA.OuterSoundness.Sound

/-! # Interpreting every original concurrent judgment -/

public section

namespace SSA.HavocResponse.Proofs

open Nom Ref SepAlg SSA.Std
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

private theorem transport {j : CJudg T (eff 𝔸)} (h : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j) :
    CDer (specs 𝔸) (eff 𝔸) (verified 𝔸) (judgment j) := by
  induction h <;> simp only [judgment, interpret, interpret_ren, CTm.subst₁, CTm.subst₂,
    CTm.substTop, interpret_subst, interpret_ssubst] at *
  case stoup => exact .stoup _
  case fst ih => exact .fst _ ih
  case snd ih => exact .snd _ ih
  case pair ih ih' => exact .pair _ ih ih'
  case top => exact .top _
  case lam ih => exact .lam _ ih
  case fix ih ih' => exact .fix ih ih'
  case fixTotal ρ hρ hw _ _ ih ih' => exact .fixTotal ρ hρ hw ih ih'
  case forgetLab ih => exact .forgetLab ih
  case sletLab ih ih' => exact .sletLab _ ih ih'
  case subLab hm ih => exact .subLab _ ih hm
  case narrowLab hl ih => exact .narrowLab _ ih hl
  case meet ih ih' => exact .meet _ ih ih'
  case frameLab f ih => exact .frameLab _ ih f
  case exLab ih => exact .exLab _ ih
  case app v hf ih => exact .app _ ih v hf
  case let_ ih => exact .let_ _ ih
  case letpair ih => exact .letpair _ ih
  case case ih ih' => exact .case _ ih ih'
  case abort => exact .abort _ _
  case sletReg ih ih' => exact .sletReg _ ih ih'
  case conseq hp ih => exact .conseq _ ih hp
  case narrowReg hl ih => exact .narrowReg _ ih hl
  case or ih ih' => exact .or _ ih ih'
  case bot => exact .bot _
  case frameReg f ih => exact .frameReg _ ih f
  case exReg ih => exact .exReg _ ih
  case forgetReg ih => exact .forgetReg ih
  case op ih => exact .op _ _ _ ih
  case opFresh hf _ ih => exact .opFresh _ _ _ hf ih
  case inhale ih =>
    exact .inhale (.conseq _ ih (star_mono (liftA_mono (refill_sub _ _)) (entails_refl _)))
  case inhaleTotal hav _ ih => rw [available hav]; exact .inhaleTotal hav ih
  case exhale hd _ ih => exact .exhale _ _ hd ih
  case observe hf _ ih => exact .observe _ _ hf ih
  case new ih => exact .new _ ih
  case fork hp _ _ ih ih' => exact .fork hp ih ih'
  case forkTotal hp hh _ _ ih ih' => exact .forkTotal hp hh ih ih'
  case join ih => exact .join ih
  case joinTotal hb _ ih => exact .joinTotal hb ih
  case detach he _ ih => exact .detach _ he ih
  case newlock hr hh _ ih => exact .newlock _ hr hh ih
  case acquire hb _ ih => exact .acquire _ hb ih
  case acquire1 hb _ ih => exact .acquire1 _ hb ih
  case release hh _ ih => exact .release _ hh ih
  case destroy ih => exact .destroy _ ih
  case subEffectReg he ih => exact .subEffectReg _ ih he
  case thenReg δ ih => exact .thenReg _ ih δ
  case thenLab δ ih => exact .thenLab _ ih δ
  case roInv hro f' f δ ih => exact .roInv _ ih hro f' f δ
  case eqEffectReg ih ihe ih' => exact .eqEffectReg _ ih ihe ih'
  case eqEffectLab hm _ _ ih ihe ih' => exact .eqEffectLab _ ih hm ihe ih'
  case reflReg ih => exact .reflReg ih
  case symmReg ih => exact .symmReg ih
  case transReg ih ih' => exact .transReg ih ih'
  case eqConseq hp ih => exact .eqConseq ih hp
  case eqNarrowReg hl ih => exact .eqNarrowReg ih hl
  case eqOr ih ih' => exact .eqOr ih ih'
  case eqEx ih => exact .eqEx ih
  case eqBot => exact .eqBot
  case eqFrameReg f ih => exact .eqFrameReg ih f
  case effReg hl ih => exact .effReg ih hl
  case reflLab ih => exact .reflLab ih
  case symmLab ih => exact .symmLab ih
  case transLab ih ih' => exact .transLab ih ih'
  case eqSubLab hm ih => exact .eqSubLab ih hm
  case eqNarrowLab hl ih => exact .eqNarrowLab ih hl
  case eqFrameLab f ih => exact .eqFrameLab ih f
  case effLab hl hm ih => exact .effLab ih hl hm
  case congFst ih => exact .congFst ih
  case congSnd ih => exact .congSnd ih
  case congPair ih ih' => exact .congPair ih ih'
  case congLam ih => exact .congLam _ ih
  case congFix ih ih' => exact .congFix ih ih'
  case congSletLab ih ih' => exact .congSletLab ih ih'
  case congApp v ih => exact .congApp ih v
  case congLet ih => exact .congLet ih
  case congLetpair ih => exact .congLetpair ih
  case congOp ih => exact .congOp _ _ ih
  case congOpFresh hf _ ih => exact .congOpFresh _ _ hf ih
  case congCase ih ih' => exact .congCase ih ih'
  case congSletReg ih ih' => exact .congSletReg ih ih'
  case andBeta1 ih ih' => exact .andBeta1 ih ih'
  case andBeta2 ih ih' => exact .andBeta2 ih ih'
  case andEta ih ih' => exact .andEta ih ih'
  case topEta ih ih' => exact .topEta ih ih'
  case arrEta ih ih' => exact .arrEta ih' ih
  case stoupBetaLab ih ih' => exact .stoupBetaLab ih ih'
  case arrBeta ih ih' => exact .arrBeta ih ih'
  case letBeta ih ih' => exact .letBeta ih ih'
  case prodBeta ih ih' => exact .prodBeta ih ih'
  case prodEta ih ih' => exact .prodEta ih ih'
  case sumBetaL ih ih' => exact .sumBetaL ih ih'
  case sumBetaR ih ih' => exact .sumBetaR ih ih'
  case sumEta ih ih' => exact .sumEta ih ih'
  case stoupBetaReg ih ih' => exact .stoupBetaReg ih ih'
  case fixBeta ih ih' => exact .fixBeta ih ih'
  case fixNat ih ih' => exact .fixNat ih ih'
  case fixDiag ih ih' => exact .fixDiag ih ih'
  case zeroEta u _ _ ih ih' => exact .zeroEta u ih ih'
  case rewrite r he _ _ ih ih' => exact .rewrite (interpret r) he ih ih'
  case fixUnique ρ hρ hw _ _ _ ih ih' ihe => exact .fixUnique ρ hρ hw ih ih' ihe
  case congInhale ih =>
    exact .congInhale (.eqConseq ih (star_mono (liftA_mono (refill_sub _ _)) (entails_refl _)))
  case congExhale hd _ ih => exact .congExhale _ hd ih
  case congObserve hf _ ih => exact .congObserve _ hf ih
  case congNew ih => exact .congNew ih
  case ghostAssnInhale he _ ih => rw [← Assn.ext he]; exact .reflReg ih
  case ghostAssnExhale he _ ih => exact .ghostAssnExhale _ he ih
  case ghostAssnObserve he _ ih => exact .ghostAssnObserve _ he ih
  case congFork hp _ _ ih ih' => exact .congFork hp ih ih'
  case congJoin ih => exact .congJoin ih
  case congDetach he _ ih => exact .congDetach he ih
  case congNewlock hr _ ih => exact .congNewlock hr ih
  case congAcquire ih => exact .congAcquire ih
  case congRelease ih => exact .congRelease ih
  case congDestroy ih => exact .congDestroy ih
  case law hl _ _ _ ihT ih ih' => exact .law' (laws ihT hl) ih ih'

theorem sound {j : CJudg T (eff 𝔸)} (h : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j) :
    (judgment j).Sem (fun _ => poolEq 𝔸) (effSem 𝔸) :=
  OuterSoundness.sound equivariant noInvent Heap.w1 w2 localAct (locksPrecise_of_precise thr_precise)
    specs_valid (fun ha => AgreeAt.teqAt equivariant noInvent Heap.w1
      (locksPrecise_of_precise thr_precise) ha) (transport h)

end SSA.HavocResponse.Proofs
