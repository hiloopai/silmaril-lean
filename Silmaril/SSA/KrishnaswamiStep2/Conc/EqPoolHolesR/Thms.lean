module

public import Silmaril.SSA.KrishnaswamiPoolContexts.Conc.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqPoolR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.EqPoolHolesR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHolesR.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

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

theorem CDerOn.sem_pool_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemSeg ((EqSem.ofTEq T hE hI hW1).pick (Designated.SC.EqSem.poolR T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  CDerOn.proof_sem_pool_seg hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU h

/-- **(T2) on runs, with the laws of threads.**  An equation at the flag `true` that is derived with
the rules `R` holds of the equality of pools on runs, under the hypotheses of `CDerOn.sem_pool_seg`. -/
theorem CDerOn.eq_sound_pool_thr_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (Ref.CEqJ.judg true j)) : j.Holds (Designated.SC.EqSem.poolR T hE hI hW1 hL) := by
  have := CDerOn.sem_pool_seg hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU h
  cases j <;> exact this

/-- **(T2) on runs, for regions, with the laws of threads.**  An equation of regions at the flag
`true` that is derived with the rules `R`: both sides are valid, and their pools are equal on runs
at each part of the precondition, under the hypotheses of `CDerOn.sem_pool_seg`. -/
theorem CDerOn.poolEqAt_thr_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAtR r r' P :=
  (Designated.Ref.ceqReg_poolR_iff hE hI hW1 hL).1
    (CDerOn.eq_sound_pool_thr_seg hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU (j := .reg L r r' P)
      h)

theorem CDerOn.ctxEq_thr_seg [Nonempty T.Fml] {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    SSA.Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL (Designated.Ref.ceqReg_pool_of_poolR hE hI hW1 hL
    (CDerOn.eq_sound_pool_thr_seg hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU (j := .reg L r r' P)
      h))

section T3

variable [Nonempty T.Fml] (hnb : ∀ a w, I.mach.step a w ≠ some ∅)

include hnb

/-- **(T3) for `out⁺`, with no law of threads.**  An equation of regions that is derived with no law of
threads, with any rules, is an equality by programs with holes, for `out⁺`. -/
theorem CDerOn.ctxEqR_inner_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    SSA.Pool.Fill.CtxEqR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEqR hE hI hW1 hnb hL
    (CDerOn.eq_sound_pool_inner hE hI hW1 hnb hL hSg h𝓔 hAx hA1 (j := .reg L r r' P) h)

/-- **(T3) for `out⁺`, with the laws of threads**, under the hypotheses of `CDerOn.sem_pool_seg`. -/
theorem CDerOn.ctxEqR_thr_seg {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    SSA.Pool.Fill.CtxEqR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEqR hE hI hW1 hnb hL
    (CDerOn.eq_sound_pool_thr_seg hE hI hW1 hL hSg h𝓔 hAx hA1 hLaw hDet hU (j := .reg L r r' P)
      h)

end T3

end Ref

end SSA.Vff77e904
