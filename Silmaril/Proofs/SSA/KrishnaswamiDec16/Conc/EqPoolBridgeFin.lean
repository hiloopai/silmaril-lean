module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolBridgeFin.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolBridgeFin.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

theorem proof_poolBridgeTFinD16 (T : ThrModelD16 I) (hL : ∀ a, I.mach.LocalAct a)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    PoolBridgeTFinD16 T :=
  fun h =>
    ⟨h.showsFin hW1 (ModelD16.mt_persAct hL hW1) (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
        T.sem_smul monotone_const monotone_const,
      h.symm.showsFin hW1 (ModelD16.mt_persAct hL hW1) (ModelD16.mt_equivariant hE)
        (ModelD16.mt_noInvent hI hW1) T.sem_smul monotone_const monotone_const⟩

end Ref

end SSA
