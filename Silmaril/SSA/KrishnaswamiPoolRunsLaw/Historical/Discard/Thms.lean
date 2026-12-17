module

public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Historical.Discard.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolRunsLaw.Historical.Discard

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsLaw.lean
   Revision 3e4adae77e3afa317270ccc6437a6a327a5cf402.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-runs-law.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- **The laws by `ro` on the order, at a region, from those on trees.**  The typing premise of the
region that is left out, doubled or moved is valid on runs with its effect clause on the order, at
an effect with `ro`: its tree has `RoR` at each part of the precondition.  For `discard` the premise
is in the total mode, and its first segment does not diverge. -/
theorem _root_.SSA.V3e4adae.Ref.poolRoLawsOrder (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {𝓔 : CEffAlg T} (h : SSA.V3e4adae.Ref.PoolRoLawsTrees T) : PoolRoLawsOrder T 𝓔 :=
  PoolLawProofs.historical hE hI hW1 h

end SSA.Designated.Ref
