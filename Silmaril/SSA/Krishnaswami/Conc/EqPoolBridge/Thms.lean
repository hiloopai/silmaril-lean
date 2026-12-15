module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLawBase.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolBridge.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The bridge holds (notes/concurrent/proofs-pools.md (P9) (a))

`PoolBridge T` of `EqPoolLawBase.lean` is `Pool.Equiv.of_agreeNom` (`Thread/PoolBridgeCut.lean`) at
the machine of a model: two trees of the model that agree along frames at the state of a part, and
that are safe as thread trees with the part, show the same as pools.  So the laws for pools that
are read off the laws along frames by the bridge do not depend on it.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- **The bridge, (P9) (a).** -/
theorem poolBridge (T : ThrModel I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : PoolBridge T :=
  fun hp hc hc' hs hs' hag =>
    Pool.Equiv.of_agreeNom hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
      hp hc hc' hs hs' hag

end Ref

end SSA
