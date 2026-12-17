module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRunsLaw.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.EqPoolRunsLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsLaw.lean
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
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Pool

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

/-- **What the laws ask of pools, on runs and on the order.**  The equality of pools on runs
satisfies the laws if and only if, for each instance of a law whose two sides are valid on runs, the
trees of the two sides are equal on runs at each part of the precondition. -/
theorem satOrder_pool_iff {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool} :
    SC.EqSemRuns.SatOrder (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
          {P : CAssn T Γ},
        CLaw 𝓔 Ax (fun j => j.Valid) b L r r' P → (scRuns T).ValidReg L r P →
        (scRuns T).ValidReg L r' P → PoolEqAtRuns r r' P :=
  proof_satOrder_pool_iff hE hI hW1 hL

end Pool

section Thread

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- **The goals for the laws of threads and locks, with their premises on runs**: eleven are
theorems, for every model of threads over a machine that is equivariant, with (W1); the three laws
of `fork` that are left are the hypothesis. -/
theorem poolThreadLawsRuns {𝓔 : CEffAlg T} (hF : PoolForkLawsRuns T 𝓔) :
    PoolThreadLawsRuns T 𝓔 :=
  proof_poolThreadLawsRuns hE hW1 hF

end Thread

theorem poolRoLawsOrder {𝓔 : CEffAlg T} (hEnd : RoEndsTot T 𝓔) (h : PoolRoLawsTrees T) :
    PoolRoLawsOrder T 𝓔 :=
  proof_poolRoLawsOrder hEnd h

/-- **The laws on runs and on the order, from the goals.**  For each instance of a law whose two
sides are valid on runs, the trees of the two sides are equal on runs at each part of the
precondition, if the four groups of goals hold. -/
theorem poolEqAtRuns_ofLaws {𝓔 : CEffAlg T} {Ax : CAx T}
    (hThr : PoolThreadLawsRuns T 𝓔) (hRo : PoolRoLawsOrder T 𝓔) (hIn : PoolInnerLawsRuns T Ax)
    {b : Bool} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P₁ : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid) b L s s' P₁)
    (hv : (scRuns T).ValidReg L s P₁) (hv' : (scRuns T).ValidReg L s' P₁) :
    PoolEqAtRuns s s' P₁ :=
  proof_poolEqAtRuns_ofLaws hThr hRo hIn hl hv hv'

/-- **The equality of pools on runs has every law, on the order** (`EqSemRuns.SatOrder`), from the
goals: the three laws of `fork` that are left, the laws by `ro` on the order, and the axioms of the
model with `observe` and `observe-discard`. -/
theorem satOrder_ofPool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {𝓔 : CEffAlg T} {Ax : CAx T}
    (hF : PoolForkLawsRuns T 𝓔) (hRo : PoolRoLawsOrder T 𝓔) (hIn : PoolInnerLawsRuns T Ax)
    (b : Bool) : SC.EqSemRuns.SatOrder (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax b :=
  (satOrder_pool_iff hE hI hW1 hL).2 fun hl hv hv' =>
    poolEqAtRuns_ofLaws (poolThreadLawsRuns hE hW1 hF) hRo hIn hl hv hv'

end Ref

end SSA.Vff77e904
