module

public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.Rules.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/EqTEqSound.lean`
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
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg h𝓔 hAx

/-- Use equality at a type for inner equations and four-clause pool equality for thread
equations. Only the enabled thread laws, determinacy and uniformity require pool hypotheses. -/
theorem CDerOn.sem_poolS {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemSeg ((EqSem.ofTEq T hE hI hW1).pick (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  Vff77e904.Ref.CDerOn.sem_poolS hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU h.toPrevious

/-- **(T2) for equality at a type.**  An equation derived with no law of threads, with any rules,
holds of equality at a type. -/
theorem CDerOn.eq_sound_teq {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Vff77e904.Ref.CEqJ.judg false j)) : j.Holds (EqSem.ofTEq T hE hI hW1) :=
  Vff77e904.Ref.CDerOn.eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx hA1 h.toPrevious

/-- An equation between regions derived with no law of threads, with any rules: the denotations
of its two sides are equal at the type, at each part of the precondition. -/
theorem CDerOn.teqAt_inner {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {r r' : CTm T Γ ξ l .reg}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) : TEqAt L r r' P :=
  Vff77e904.Ref.CDerOn.teqAt_inner hE hI hW1 hL hSg h𝓔 hAx hA1 h.toPrevious

/-- **(T2) for pools, with no law of threads.**  An equation derived with no law of threads, with
any rules, `eq-effect`, `det` and `fix-unif` too, holds of the equality of pools: it holds of
equality at a type, and then (P7). -/
theorem CDerOn.eq_sound_poolS_inner {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Vff77e904.Ref.CEqJ.judg false j)) : j.Holds (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL) :=
  Vff77e904.Ref.CDerOn.eq_sound_poolS_inner hE hI hW1 hL hSg h𝓔 hAx hA1 h.toPrevious

/-- An equation between regions derived with no law of threads, with any rules: both sides are
valid, and their pools show the same at each part of the precondition. -/
theorem CDerOn.poolEqAtS_inner {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {r r' : CTm T Γ ξ l .reg}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAt r r' P :=
  Vff77e904.Ref.CDerOn.poolEqAtS_inner hE hI hW1 hL hSg h𝓔 hAx hA1 h.toPrevious

/-- A thread equation holds for four-clause pool equality when it supports the enabled
thread rules. The inner equation-to-effect rules may be used. -/
theorem CDerOn.eq_sound_poolS_thr {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).Unif) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Vff77e904.Ref.CEqJ.judg true j)) : j.Holds (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL) :=
  Vff77e904.Ref.CDerOn.eq_sound_poolS_thr hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU h.toPrevious

/-- **(T1), with any rules.**  A judgement derived with any rules is safe: the equality at the
flag `false` is equality at a type, which has what every rule asks. -/
theorem CDerOn.safe_any {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SafeByThread :=
  Vff77e904.Ref.CDerOn.safe_any hE hI hW1 hL hSg h𝓔 hAx hA1 h.toPrevious

end Ref

end SSA.V2cf150ea
