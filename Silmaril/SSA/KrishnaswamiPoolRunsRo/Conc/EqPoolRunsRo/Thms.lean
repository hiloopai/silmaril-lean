module

public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolRunsRo.Conc.EqPoolRunsRo

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsRo.lean
   Revision af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50. See NOTICES/KrishnaswamiSSA/README.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- Discharge the three corrected read-only tree laws. Discard requires a return bound. -/
theorem _root_.SSA.Ref.poolRoLawsTrees (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) : PoolRoLawsTrees T :=
  proof_ro_poolRoLawsTrees hE hI hW1 hL

export _root_.SSA.Ref (poolRoLawsTrees)

end SSA.Designated.Ref
