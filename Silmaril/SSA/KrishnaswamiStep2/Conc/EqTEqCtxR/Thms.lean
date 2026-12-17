module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EraseLayers.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.EqTEqCtxR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqCtxR.lean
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
theorem CCtxDer.pool_plug_of_eq_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) :
    CEqReg (Designated.SC.EqSem.poolR T hE hI hW1 hL) L (C.plug r) (C.plug r') P :=
  CCtxDer.proof_pool_plug_of_eq_thr hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' hLaw hDet hU he hC

/-- **Contextual equivalence from an equation derived with the laws of threads, on runs.**  As
`CCtxDer.out_eq_of_eq_thrS`, with the hypotheses on the equality of pools on runs: `C[r]` and
`C[r']` have the same `out` from each state of the precondition of the context; and it is not a
fault. -/
theorem CCtxDer.out_eq_of_eq_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer.proof_out_eq_of_eq_thr hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' hLaw hDet hU he hC γ hp hj

/-- **(T3), for the contexts of the calculus, with the laws of threads, on runs**, under the
hypotheses of `CCtxDer.out_eq_of_eq_thr`. -/
theorem CDerOn.ctxEqAt_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) : SC.CtxEqAt Sg 𝓔 Ax R' L' P' r r' :=
  CDerOn.proof_ctxEqAt_thr hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' hLaw hDet hU he

/-- **(R2), down, for an equation derived with the laws of threads, on runs**, under the hypotheses
of `CCtxDer.out_eq_of_eq_thr`. -/
theorem CCtxDer.out_er_eq_of_eq_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.poolR T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w :=
  CCtxDer.proof_out_er_eq_of_eq_thr hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' hLaw hDet hU he hC γ hp hj

end Ref

end SSA.Vff77e904
