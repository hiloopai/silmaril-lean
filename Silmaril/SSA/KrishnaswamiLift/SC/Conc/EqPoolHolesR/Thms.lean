module

public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.Rules.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/EqPoolHolesR.lean`
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`.

His statements use the partial read-only rule. Silmaril obtains them
from his preceding results by inclusion of the revised derivations.
-/

public section

namespace SSA.V2cf150ea

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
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

/-- Interpret inner equations by equality at a type and thread equations by pool equality
on runs. The thread rule obligations depend on the enabled rules. -/
theorem CDerOn.sem_pool_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemSeg ((EqSem.ofTEq T hE hI hW1).pick (PoolOrders.SC.EqSem.pool T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  Vff77e904.Ref.CDerOn.sem_pool_seg hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU h.toPrevious

/-- **(T2) on runs, with the laws of threads.**  An equation at the flag `true` that is derived with
the rules `R` holds of the equality of pools on runs, under the hypotheses of `CDerOn.sem_pool_seg`. -/
theorem CDerOn.eq_sound_pool_thr_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Vff77e904.Ref.CEqJ.judg true j)) : j.Holds (PoolOrders.SC.EqSem.pool T hE hI hW1 hL) :=
  Vff77e904.Ref.CDerOn.eq_sound_pool_thr_seg hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU h.toPrevious

/-- **(T2) on runs, for regions, with the laws of threads.**  An equation of regions at the flag
`true` that is derived with the rules `R`: both sides are valid, and their pools are equal on runs
at each part of the precondition, under the hypotheses of `CDerOn.sem_pool_seg`. -/
theorem CDerOn.poolEqAt_thr_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAtR r r' P :=
  Vff77e904.Ref.CDerOn.poolEqAt_thr_seg hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU h.toPrevious

/-- A thread equation gives equality of scheduler outcomes in programs with holes,
using the hypotheses on pool equality on runs. -/
theorem CDerOn.ctxEq_thr_seg [Nonempty T.Fml] {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    SSA.Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Vff77e904.Ref.CDerOn.ctxEq_thr_seg hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU h.toPrevious

section T3

variable [Nonempty T.Fml] (hnb : ∀ a w, I.mach.step a w ≠ some ∅)

include hnb

/-- **(T3) for `out⁺`, with no law of threads.**  An equation of regions that is derived with no law of
threads, with any rules, is an equality by programs with holes, for `out⁺`. -/
theorem CDerOn.ctxEqR_inner_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    SSA.Pool.Fill.CtxEqR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Vff77e904.Ref.CDerOn.ctxEqR_inner_seg hE hI hW1 hL hSg h𝓔 hAx hnb hA1 h.toPrevious

/-- **(T3) for `out⁺`, with the laws of threads**, under the hypotheses of `CDerOn.sem_pool_seg`. -/
theorem CDerOn.ctxEqR_thr_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    SSA.Pool.Fill.CtxEqR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Vff77e904.Ref.CDerOn.ctxEqR_thr_seg hE hI hW1 hL hSg h𝓔 hAx hnb hA1 hLaw hDet hU h.toPrevious

end T3

end Ref

end SSA.V2cf150ea
