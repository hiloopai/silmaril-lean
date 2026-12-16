module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolBridgeFin.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Conc.EqPoolBridgeFin

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolBridgeFin.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

/-- **(P7) for the finite runs holds.** -/
theorem poolBridgeTFin (T : ThrModel I.toInterpretation) (hL : ∀ a, I.mach.LocalAct a)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    PoolBridgeTFin T :=
  proof_poolBridgeTFin T hL hE hI hW1

end Ref

end SSA.Interpreted
