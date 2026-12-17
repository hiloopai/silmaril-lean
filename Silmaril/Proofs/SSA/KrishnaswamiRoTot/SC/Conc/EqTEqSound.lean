module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/EqTEqSound.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg h𝓔 hAx

theorem CDerOn.proof_sem_poolS {R : Bool → CRule → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemSeg ((EqSem.ofTEq T hE hI hW1).pick (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  CDerOn.sound_seg ((EqSem.ofTEq T hE hI hW1).pick (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL)) hE hI hW1 hL hSg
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
      | true => exact PoolOrders.SC.EqSem.poolS_unifN T hE hI hW1 hL) h

theorem CDerOn.proof_eq_sound_teq {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Vff77e904.Ref.CEqJ.judg false j)) : j.Holds (EqSem.ofTEq T hE hI hW1) :=
  CDerOn.eq_sound_of hE hI hW1 hL hSg (Vff77e904.SC.EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔)
    (EqSem.ofTEq T hE hI hW1) (Vff77e904.Ref.sat_ofTEq_inner hE hI hW1 hL hAx) (hEE := hEE) hA1
    (fun _ => keepsEff_ofTEq hE hI hW1 hL) (fun _ => EqSem.ofTEq_detSound hE hI hW1 hL)
    (fun _ => EqSem.ofTEq_unif hE hI hW1)
    (fun _ => EqSem.Unif.unifN (EqSem.ofTEq_unif hE hI hW1)) h

theorem CDerOn.proof_safe_any {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SafeByThread :=
  (CDerOn.valid_of_seg hE hI hW1 hL hSg (Vff77e904.SC.EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔)
    (EqSem.ofTEq T hE hI hW1) (hEE := hEE) hA1 (fun _ => Vff77e904.Ref.sat_ofTEq_inner hE hI hW1 hL hAx)
    (fun _ => keepsEff_ofTEq hE hI hW1 hL) (fun _ => EqSem.ofTEq_detSound hE hI hW1 hL)
    (fun _ => EqSem.ofTEq_unif hE hI hW1)
    (fun _ => EqSem.Unif.unifN (EqSem.ofTEq_unif hE hI hW1)) h).1

end SSA.V029ee33c.Ref
