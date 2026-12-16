module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolBridgeFin.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolBridgeFin.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

theorem proof_poolBridgeTFinRev (T : ThrModel I) (hL : ∀ a, I.mach.LocalAct a)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    PoolBridgeTFinRev T :=
  fun h =>
    ⟨h.showsFin hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
        T.sem_smul monotone_const monotone_const,
      h.symm.showsFin hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
        (Model.mt_noInvent hI hW1) T.sem_smul monotone_const monotone_const⟩

end Ref

end SSA
