module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EqTEqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolHolesR.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Conc/EqPoolHolesR.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg h𝓔 hAx

theorem CDerOn.proof_sem_pool_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemSeg ((EqSem.ofTEq T hE hI hW1).pick (Designated.SC.EqSem.poolR T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  CDerOn.sound_seg ((EqSem.ofTEq T hE hI hW1).pick (Designated.SC.EqSem.poolR T hE hI hW1 hL)) hE hI hW1 hL hSg
    (Vff77e904.SC.EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔) (hEE := hEE) hA1
    (fun b hc => by
      cases b with
      | false => exact Vff77e904.Ref.sat_ofTEq_inner hE hI hW1 hL hAx
      | true => exact hLaw hc)
    (fun _ => keepsEff_ofTEq hE hI hW1 hL)
    (fun b hc => by
      cases b with
      | false => exact EqSem.ofTEq_detSound hE hI hW1 hL
      | true => exact hDet hc)
    (fun b hc => by
      cases b with
      | false => exact EqSem.ofTEq_unif hE hI hW1
      | true => exact hU hc)
    (fun b _ => by
      cases b with
      | false => exact EqSem.Unif.unifN (EqSem.ofTEq_unif hE hI hW1)
      | true => exact Designated.SC.EqSem.poolR_unifN T hE hI hW1 hL) h

theorem CDerOn.proof_eq_sound_pool_thr_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Ref.CEqJ.judg true j)) : j.Holds (Designated.SC.EqSem.poolR T hE hI hW1 hL) := by
  have := CDerOn.proof_sem_pool_seg hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 hLaw hDet hU h
  cases j <;> exact this

theorem CDerOn.proof_poolEqAt_thr_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAtR r r' P :=
  (Designated.Ref.ceqReg_poolR_iff hE hI hW1 hL).1
    (CDerOn.proof_eq_sound_pool_thr_seg hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 hLaw hDet hU (j := .reg L r r' P)
      h)

theorem CDerOn.proof_ctxEq_thr_seg [Nonempty T.Fml] {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    SSA.Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL (Designated.Ref.ceqReg_pool_of_poolR hE hI hW1 hL
    (CDerOn.proof_eq_sound_pool_thr_seg hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 hLaw hDet hU (j := .reg L r r' P)
      h))

section T3

variable [Nonempty T.Fml] (hnb : ∀ a w, I.mach.step a w ≠ some ∅)

include hnb

theorem CDerOn.proof_ctxEqR_thr_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    SSA.Pool.Fill.CtxEqR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEqR hE hI hW1 hnb hL
    (CDerOn.proof_eq_sound_pool_thr_seg hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 hLaw hDet hU (j := .reg L r r' P)
      h)

end T3

end Ref

end SSA.Va743ddf4
