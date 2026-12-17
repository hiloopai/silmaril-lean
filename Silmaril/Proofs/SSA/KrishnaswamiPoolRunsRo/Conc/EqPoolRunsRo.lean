module

public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsRo.lean
   Revision af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem proof_ro_poolRoLawsTrees (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) : PoolRoLawsTrees T where
  discard _ _ hro hv hv' :=
    Pool.EquivRet.discard_roR hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul hro hv hv'
  duplicate _ _ hr hro hv hv' :=
    Pool.EquivRet.duplicate_roR hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul hr hro hv hv'
  commuteRo _ _ _ hr hro₁ hro₂ hv hv' :=
    Pool.EquivRet.commute_roR hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul hr hro₁ hro₂ hv hv'

end SSA.Designated.Ref
