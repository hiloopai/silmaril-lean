module

public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqTEqPoolR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.EqPoolHolesR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHolesR.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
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

/-- **A judgement derived with the rules `R` has its meaning, with equality at a type for the
equations at the flag `false` and the equality of pools on runs for those at `true`.**  As
`CDerOn.sem_pool`, for `EqSem.poolR`: it is to satisfy the laws, where `R true` has the rule `law`, and
to have what the rules `det` and `fix-unif` ask, where `R true` has them.  Nothing is asked for the
rule `fix-unif` for names: the equality of pools on runs has what it asks (`EqSem.poolR_unifN`). -/
theorem CDerOn.sem_poolR {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.Sem ((EqSem.ofTEq T hE hI hW1).pick (EqSem.poolR T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) :=
  CDerOn.proof_sem_poolR hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU h

/-- **(T2) on runs, with the laws of threads.**  An equation at the flag `true` that is derived with
the rules `R` holds of the equality of pools on runs, under the hypotheses of `CDerOn.sem_poolR`. -/
theorem CDerOn.eq_sound_poolR_thr {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif) {j : CEqJ T}
    (h : CDerOn Sg.lift 𝓔 Ax R (j.judg true)) : j.Holds (EqSem.poolR T hE hI hW1 hL) := by
  have := CDerOn.sem_poolR hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU h
  cases j <;> exact this

/-- **(T2) on runs, for regions, with the laws of threads.**  An equation of regions at the flag
`true` that is derived with the rules `R`: both sides are valid, and their pools are equal on runs
at each part of the precondition, under the hypotheses of `CDerOn.sem_poolR`. -/
theorem CDerOn.poolEqAtR_thr {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAtR r r' P :=
  (ceqReg_poolR_iff hE hI hW1 hL).1
    (CDerOn.eq_sound_poolR_thr hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU (j := .reg L r r' P) h)

/-- **(T3) for `out`, with the laws of threads, from the equality on runs.**  As `CDerOn.ctxEq_thr`
(`SC/Conc/EqPoolHolesT3.lean`), with the hypotheses on the equality of pools on runs: an equation on
runs is one of the order of four clauses (`ceqReg_pool_of_poolR`), which is an equality by programs
with holes.  No action is asked not to block. -/
theorem CDerOn.ctxEq_thrR [Nonempty T.Fml] {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL (ceqReg_pool_of_poolR hE hI hW1 hL
    (CDerOn.eq_sound_poolR_thr hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU (j := .reg L r r' P) h))

section T3

variable [Nonempty T.Fml] (hnb : ∀ a w, I.mach.step a w ≠ some ∅)

include hnb

/-- **(T3) for `out⁺`, with no law of threads.**  An equation of regions that is derived with no law of
threads, with any rules, is an equality by programs with holes, for `out⁺`. -/
theorem CDerOn.ctxEqR_inner {R : Bool → CRuleD16 → Prop}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEqR hE hI hW1 hnb hL
    (CDerOn.eq_sound_poolR_inner hE hI hW1 hnb hL hSg h𝓔 hAx (j := .reg L r r' P) h)

/-- **(T3) for `out⁺`, with the laws of threads**, under the hypotheses of `CDerOn.sem_poolR`. -/
theorem CDerOn.ctxEqR_thr {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEqR hE hI hW1 hnb hL
    (CDerOn.eq_sound_poolR_thr hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU (j := .reg L r r' P) h)

end T3

end Ref

end SSA.RunOrder
