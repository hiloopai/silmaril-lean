module

public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.EqTEqCtxR.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EraseLayers.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolHolesR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.EqTEqCtxR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqCtxR.lean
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
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg hAx

omit [Nonempty T.Fml] in
/-- **A typed context keeps a derived equation on runs.**  The equation is derived with the rules
`R`, with the laws of threads, and the context is typed with any rules.  Then `C[r] = C[r']` holds
of the equality of pools on runs. -/
theorem CCtxDer.poolR_plug_of_eq_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) :
    CEqReg (EqSem.poolR T hE hI hW1 hL) L (C.plug r) (C.plug r') P :=
  CCtxDer.proof_poolR_plug_of_eq_thr hE hI hW1 hL hSg hAx h𝓔 hLaw hDet hU he hC

/-- **Contextual equivalence from an equation derived with the laws of threads, on runs.**  As
`CCtxDer.out_eq_of_eq_thr`, with the hypotheses on the equality of pools on runs: `C[r]` and `C[r']`
have the same `out` from each state of the precondition of the context; and it is not a fault. -/
theorem CCtxDer.out_eq_of_eq_thrR (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer.proof_out_eq_of_eq_thrR hE hI hW1 hL hSg hAx h𝓔 hLaw hDet hU he hC γ hp hj

/-- **(T3), for the contexts of the calculus, with the laws of threads, on runs**, under the
hypotheses of `CCtxDer.out_eq_of_eq_thrR`. -/
theorem CDerOn.ctxEqAt_thrR (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) : RunOrder.SC.CtxEqAt Sg 𝓔 Ax R' L' P' r r' :=
  CDerOn.proof_ctxEqAt_thrR hE hI hW1 hL hSg hAx h𝓔 hLaw hDet hU he

/-- **(R2), down, for an equation derived with the laws of threads, on runs**, under the hypotheses
of `CCtxDer.out_eq_of_eq_thrR`. -/
theorem CCtxDer.out_er_eq_of_eq_thrR (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w :=
  CCtxDer.proof_out_er_eq_of_eq_thrR hE hI hW1 hL hSg hAx h𝓔 hLaw hDet hU he hC γ hp hj

end Ref

end SSA.RunOrder
