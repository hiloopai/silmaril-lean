module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolBridgeFin.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolBridgeFin.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

theorem proof_poolBridgeTFin (T : ThrModel I.toInterpretation) (hL : ∀ a, I.mach.LocalAct a)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    PoolBridgeTFin T :=
  fun h =>
    ⟨h.showsFin hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
        T.sem_smul monotone_const monotone_const,
      h.symm.showsFin hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
        (Model.mt_noInvent hI hW1) T.sem_smul monotone_const monotone_const⟩

end Ref

end SSA.Interpreted
