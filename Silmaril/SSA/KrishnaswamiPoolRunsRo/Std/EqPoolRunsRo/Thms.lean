module

public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Conc.EqPoolRunsRo.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Std.SoundRunsOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRunsRo.lean
   Revision af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.Designated.SC.Std

open Nom SepAlg SSA.Designated.Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The standard SC heap satisfies the corrected read-only tree laws. -/
theorem _root_.SSA.SC.Std.poolRoLawsTrees_std : PoolRoLawsTrees (thr 𝔸) :=
  SSA.Ref.poolRoLawsTrees SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16

export _root_.SSA.SC.Std (poolRoLawsTrees_std)

end SSA.Designated.SC.Std
