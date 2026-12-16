module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolLawBase.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolBridge.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- **The bridge, (P9) (a).** -/
theorem poolBridgeRev (T : ThrModel I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : PoolBridgeRev T :=
  fun hp hc hc' hs hs' hag =>
    Pool.EquivRev.of_agreeNom hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
      hp hc hc' hs hs' hag

end Ref

end SSA
