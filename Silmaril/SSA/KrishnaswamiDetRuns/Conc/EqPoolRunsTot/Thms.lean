module

public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Return.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EqPoolRunsLaw.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDetRuns.Conc.EqPoolRunsTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsTot.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.Ref

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- Total safety eliminates the bottom alternative at a part with a start. -/
theorem roEndsTot {𝓔 : CEffAlg T} : RoEndsTot T 𝓔 :=
  proof_roEndsTot

end SSA.V4b3f8f5b.Ref
