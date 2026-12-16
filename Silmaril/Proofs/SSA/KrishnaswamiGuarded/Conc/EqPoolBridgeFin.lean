module

public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EqPoolBridgeFin.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolBridgeFin.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

namespace SSA.Guarded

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

end SSA.Guarded
