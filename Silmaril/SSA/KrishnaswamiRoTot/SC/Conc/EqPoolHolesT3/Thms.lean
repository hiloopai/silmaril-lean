module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/EqPoolHolesT3.lean` at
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} [Nonempty T.Fml]

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg hAx

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}

theorem CDerOn.ctxEq_inner (h𝓔 : 𝓔.ActValid) {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL
    (CDerOn.eq_sound_poolS_inner hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 (j := .reg L r r' P) h)

theorem CDerOn.ctxEq_thrS (h𝓔 : 𝓔.ActValid) {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL
    (CDerOn.eq_sound_poolS_thr hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 hLaw hDet hU (j := .reg L r r' P) h)

theorem CEq.ctxEq_inner (h𝓔 : 𝓔.ActValid) (hA1 : 𝓔.NoAcquire1)
    (h : CDerOn Sg.lift 𝓔 Ax CRule.EqEffFalse (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.ctxEq_inner hE hI hW1 hL hSg hAx h𝓔 (fun _ _ => hA1) CRule.EqEffFalse.noTrue h

theorem CEq.ctxEq_thrS (h𝓔 : 𝓔.ActValid) (hA1 : 𝓔.NoAcquire1)
    (hLaw : Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax CRule.EqEffFalse (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.ctxEq_thrS hE hI hW1 hL hSg hAx h𝓔 (fun _ _ => hA1) CRule.EqEffFalse.noTrue (fun _ => hLaw) (fun _ => hDet)
    (fun _ => hU) h

end SSA.V029ee33c.Ref
