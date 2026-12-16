module

public import Silmaril.SSA.Refinement.PoolSwitch.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Conc.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoalsR.Thms

/-!
# The run comparison on the SC machine underlying an RA model

Silmaril adapter for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/refinement.md` §4.14(c) at
`a441ece4e35d27052668bcae6e5d6c80b7911760`.
-/

@[expose] public section

namespace SSA.Designated.Ref.PoolSwitch

open _root_.SSA.Designated.SC Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
  {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W Mem : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} (R : SSA.RAV.Over I.Mt Mem)

/-- Select equality on runs without changing the historical `eqPool R`. -/
noncomputable abbrev eqPoolR : EqSem T :=
  EqSem.poolR T (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R)

end SSA.Designated.Ref.PoolSwitch
