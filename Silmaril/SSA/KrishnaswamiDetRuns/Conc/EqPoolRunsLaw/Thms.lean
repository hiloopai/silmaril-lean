module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EqPoolRunsLaw.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDetRuns.Conc.EqPoolRunsLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsLaw.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Pool

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

theorem satOrder_pool_iff {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool} :
    SC.EqSemRuns.SatOrder (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
          {P : CAssn T Γ},
        SSA.RunOrder.Ref.CLaw 𝓔 Ax (fun j => CJudg.ValidOrder j) b L r r' P → (scRuns T).ValidReg L r P →
        (scRuns T).ValidReg L r' P → PoolEqAtRuns r r' P :=
  proof_satOrder_pool_iff hE hI hW1 hL

end Pool

section Thread

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem poolThreadLawsRuns {𝓔 : CEffAlg T} (hF : PoolForkLawsRuns T 𝓔) :
    PoolThreadLawsRuns T 𝓔 :=
  proof_poolThreadLawsRuns hE hW1 hF

end Thread

theorem poolRoLawsOrder {𝓔 : CEffAlg T} (hEnd : RoEndsTot T 𝓔) (h : PoolRoLawsTrees T) :
    PoolRoLawsOrder T 𝓔 :=
  proof_poolRoLawsOrder hEnd h

theorem poolEqAtRuns_ofLaws {𝓔 : CEffAlg T} {Ax : CAx T}
    (hThr : PoolThreadLawsRuns T 𝓔) (hRo : PoolRoLawsOrder T 𝓔) (hIn : PoolInnerLawsRuns T Ax)
    {b : Bool} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P₁ : CAssn T Γ}
    (hl : SSA.RunOrder.Ref.CLaw 𝓔 Ax (fun j => CJudg.ValidOrder j) b L s s' P₁)
    (hv : (scRuns T).ValidReg L s P₁) (hv' : (scRuns T).ValidReg L s' P₁) :
    PoolEqAtRuns s s' P₁ :=
  proof_poolEqAtRuns_ofLaws hThr hRo hIn hl hv hv'

theorem satOrder_ofPool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {𝓔 : CEffAlg T} {Ax : CAx T}
    (hF : PoolForkLawsRuns T 𝓔) (hRo : PoolRoLawsOrder T 𝓔) (hIn : PoolInnerLawsRuns T Ax)
    (b : Bool) : SC.EqSemRuns.SatOrder (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax b :=
  (satOrder_pool_iff hE hI hW1 hL).2 fun hl hv hv' =>
    poolEqAtRuns_ofLaws (poolThreadLawsRuns hE hW1 hF) hRo hIn hl hv hv'

end SSA.V4b3f8f5b.Ref
