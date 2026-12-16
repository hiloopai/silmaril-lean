module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolBridgeFin.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqPoolBridgeFin

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolBridgeFin.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- **(P7) for the finite runs holds.** -/
theorem poolBridgeTFinD16 (T : ThrModelD16 I) (hL : ∀ a, I.mach.LocalAct a)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    PoolBridgeTFinD16 T :=
  proof_poolBridgeTFinD16 T hL hE hI hW1

end Ref

end SSA
