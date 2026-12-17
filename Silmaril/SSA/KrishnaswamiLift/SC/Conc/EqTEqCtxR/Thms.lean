module

public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqCtxR.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.EraseLayers.Defs

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/EqTEqCtxR.lean`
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
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) :
    CEqReg (PoolOrders.SC.EqSem.pool T hE hI hW1 hL) L (C.plug r) (C.plug r') P :=
  Vff77e904.Ref.CCtxDer.pool_plug_of_eq_thr hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' hLaw hDet hU he.toPrevious
    hC.toPrevious

/-- **Contextual equivalence from an equation derived with the laws of threads, on runs.**  As
`CCtxDer.out_eq_of_eq_thrS`, with the hypotheses on the equality of pools on runs: `C[r]` and
`C[r']` have the same `out` from each state of the precondition of the context; and it is not a
fault. -/
theorem CCtxDer.out_eq_of_eq_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  Vff77e904.Ref.CCtxDer.out_eq_of_eq_thr hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' hLaw hDet hU he.toPrevious
    hC.toPrevious γ hp hj

/-- **(T3), for the contexts of the calculus, with the laws of threads, on runs**, under the
hypotheses of `CCtxDer.out_eq_of_eq_thr`. -/
theorem CDerOn.ctxEqAt_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) : SC.CtxEqAt Sg 𝓔 Ax R' L' P' r r' :=
  SC.CtxEqAt.ofPrevious
    (Vff77e904.Ref.CDerOn.ctxEqAt_thr hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' hLaw hDet hU he.toPrevious)

/-- **(R2), down, for an equation derived with the laws of threads, on runs**, under the hypotheses
of `CCtxDer.out_eq_of_eq_thr`. -/
theorem CCtxDer.out_er_eq_of_eq_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.pool T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.pool T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w :=
  Vff77e904.Ref.CCtxDer.out_er_eq_of_eq_thr hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' hLaw hDet hU he.toPrevious
    hC.toPrevious γ hp hj

end Ref

end SSA.V2cf150ea
