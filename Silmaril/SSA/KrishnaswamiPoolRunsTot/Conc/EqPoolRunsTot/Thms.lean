module

public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Return.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolRunsTot.Conc.EqPoolRunsTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsTot.lean
   Revision 3a3081d7765744e3923f6407a11dfff9a05bec73.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-total.md. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- Total run validity and the read-only effect give a return bound wherever the part admits a start. -/
theorem _root_.SSA.Ref.roEndsTot {𝓔 : CEffAlg T} : RoEndsTot T 𝓔 :=
  _root_.SSA.Ref.proof_td_roEndsTot

export _root_.SSA.Ref (roEndsTot)

end SSA.Designated.Ref
