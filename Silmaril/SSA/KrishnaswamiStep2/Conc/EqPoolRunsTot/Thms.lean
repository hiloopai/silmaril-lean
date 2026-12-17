module

public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Return.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRunsLaw.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.EqPoolRunsTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsTot.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- **A region typed in the total mode at an effect with `ro` ends, on the order.**  `RoEndsTot` is
a theorem: the total triple of the region leaves the first half of `ro` on the order, at a part
with a start.  Nothing is asked of the model. -/
theorem roEndsTot {𝓔 : CEffAlg T} : RoEndsTot T 𝓔 :=
  proof_roEndsTot

end Ref

end SSA.Vff77e904
