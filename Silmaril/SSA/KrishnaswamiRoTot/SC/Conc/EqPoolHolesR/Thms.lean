module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqTEqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Conc.EqPoolHolesR

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/EqPoolHolesR.lean` at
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

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg h𝓔 hAx

theorem CDerOn.sem_pool_seg {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemSeg ((EqSem.ofTEq T hE hI hW1).pick (PoolOrders.SC.EqSem.pool T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  CDerOn.proof_sem_pool_seg hE hI hW1 hL hSg h𝓔 hAx hA1 hEE hLaw hDet hU h

theorem CDerOn.eq_sound_pool_thr_seg {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Vff77e904.Ref.CEqJ.judg true j)) :
    j.Holds (PoolOrders.SC.EqSem.pool T hE hI hW1 hL) := by
  have := CDerOn.sem_pool_seg hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 hLaw hDet hU h
  cases j <;> exact this

theorem CDerOn.poolEqAt_thr_seg {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAtR r r' P :=
  (PoolOrders.Ref.ceqReg_pool_iff hE hI hW1 hL).1
    (CDerOn.eq_sound_pool_thr_seg hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 hLaw hDet hU (j := .reg L r r' P)
      h)

theorem CDerOn.ctxEq_thr_seg [Nonempty T.Fml] {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL (PoolOrders.Ref.ceqReg_poolS_of_pool hE hI hW1 hL
    (CDerOn.eq_sound_pool_thr_seg hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 hLaw hDet hU (j := .reg L r r' P)
      h))

section T3

variable [Nonempty T.Fml] (hnb : ∀ a w, I.mach.step a w ≠ some ∅)

include hnb

theorem CDerOn.ctxEqR_inner_seg {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEqR hE hI hW1 hnb hL
    (CDerOn.eq_sound_pool_inner hE hI hW1 hnb hL hSg h𝓔 hAx (hEE := hEE) hA1 (j := .reg L r r' P) h)

theorem CDerOn.ctxEqR_thr_seg {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEqR hE hI hW1 hnb hL
    (CDerOn.eq_sound_pool_thr_seg hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 hLaw hDet hU (j := .reg L r r' P)
      h)

end T3

end SSA.V029ee33c.Ref
